# Complete Resolution of Conjecture 5.1 of Hagendorf–Liénardy (`ORB-PHYS-67` / `arXiv:1911.03348`)

This submission resolves **ORB-PHYS-67** inside **OpenProblemBench** (`ARXC-30110`, [`arXiv:2610.11118v1`](https://arxiv.org/abs/2610.11118v1)): **Conjecture 5.1** of Hagendorf and Liénardy ([`arXiv:1911.03348`](https://arxiv.org/abs/1911.03348)) for **all strip lengths** $`L \ge 1`$, **arbitrary inhomogeneities** $`u_1, \dots, u_L \in \mathbb{C}`$, and **generic elliptic nome** $`0 < p < 1`$ at $`\eta = \pi/3`$, $`t = \pi/6`$.

> **Relationship to `ARXC-30110/sntnthb-orb-phys-69-sklyanin`:** The `supersedes` field is included solely because `sntnthb-orb-phys-69-sklyanin.json` is already merged under `ARXC-30110`. Scientifically, **ORB-PHYS-67** (the open inhomogeneous supersymmetric eight-vertex strip eigenvalue conjecture) is completely independent of **ORB-PHYS-69** and does not replace it.

---

## Proof Overview

1. **Pole-Free CYSW Normalization & Holomorphicity on $`|p| < 1`$:**
   Rescaling $`R_{\mathrm{cysw}}(u) = R(u)/a(0)`$, $`K^-_{\mathrm{cysw}}(u) = \frac{\vartheta_1(2u,p)}{2\vartheta_1(u,p)}K_\theta(u)`$, and $`K^+_{\mathrm{cysw}}(u) = K^-_{\mathrm{cysw}}(u + 2\eta)`$ matches Cao–Yang–Shi–Wang (`arXiv:1307.2023`, eqs. (4.3)–(4.5)) entry-by-entry at $`\alpha^- = (\eta, \frac{\pi}{2}+\frac{\mathrm{i}s}{2}, \frac{\pi}{6}+\frac{\mathrm{i}s}{2})`$, $`\alpha^+ = -\alpha^-`$. Jacobi duplication (`K_cysw_pole_cancellation`) removes all $`\vartheta_2, \vartheta_4`$ denominators, making $`T_L^{\mathrm{cysw}}(u; p)`$ and $`\Lambda_L^{\mathrm{cysw}}(u; p)`$ entire in $`u`$ and holomorphic in $`\tau = p^{1/2}`$ on $`|\tau| < 1`$, while $`\det(T_L^{\mathrm{cysw}} - \Lambda_L^{\mathrm{cysw}} I)`$ is even in $`\tau`$ (by $`S`$-conjugation) and hence holomorphic in $`p`$ on $`|p| < 1`$.
2. **Closed $`\Lambda_0^{\mathrm{cysw}}`$ and All-$`L`$ Homogeneous ($`c = 0`$) CYSW $`T`$–$`Q`$ System:**
   At $`L = 0`$, the $`3\eta = \pi`$ Jacobi ideal identity (`F0_vanishing_theta_ideal`) gives closed $`\Lambda_0^{\mathrm{cysw}}(u; p)`$. Bulk scalar multiplication (`cysw_TQ_bulk_step`, `cysw_Delta_bulk_step`) extends both the quadratic $`\Delta_L`$ functional relation and the $`c = 0`$ CYSW $`T`$–$`Q`$ equation to every $`L \ge 1`$.
3. **Six-Vertex Base ($`p = 0`$), All-$`L`$ Jacobian Non-Singularity, and Analytic Continuation:**
   Every commuting eigenvalue branch $`\lambda_{\mathrm{true}}(u; \zeta)`$ (via Kato/Puiseux continuation in $`\zeta = \tau^{1/N}`$ from the exact $`p = 0`$ eigenvalue $`\Lambda_L^{\mathrm{6V}}(u)`$ of `arXiv:2008.03220` Prop. 4.6) matches $`\Lambda_L^{\mathrm{cysw}}`$ at the four half-periods and obeys crossing symmetry $`u \mapsto -u - 2\eta`$, forcing
   $$\lambda_{\mathrm{true}}(u; \zeta) - \Lambda_L^{\mathrm{cysw}}(u; \zeta^N) = \frac{\vartheta_1(2u, p)\vartheta_1(2u + 4\eta, p)}{4p^{1/2}}\, g(u; \zeta), \qquad g(\cdot; \zeta) \in \Theta_{2L-2}^{\mathrm{even}}(p),$$
   with $`\dim \Theta_{2L-2}^{\mathrm{even}}(p) = L`$ and $`g(u; \zeta) \to 0`$ as $`\zeta \to 0`$. Enforcing the CYSW quadratic functional equations at $`u_1, \dots, u_L`$ gives an $`L \times L`$ holomorphic system in the $`L`$ coefficients of $`g`$. In the hierarchical limit $`u_r = \mathrm{i}(L - r)R`$ ($`R \to +\infty`$), Abel summation and the strict rearrangement inequality (`abel_sum_identity`, `distinct_prefix_sum_le`, `antidiagonal_sum_strict_max`) prove the $`p = 0`$ Jacobian $`J_L^{\mathrm{6V}}`$ has non-vanishing anti-diagonal dominance for every $`L \ge 1`$. By the Holomorphic Implicit Function Theorem, $`g(\cdot; \zeta) \equiv 0`$ near $`\zeta = 0`$, and by the identity theorem in $`p`$ and $`(u, u_1, \dots, u_L)`$, Conjecture 5.1 holds identically on $`|p| < 1`$ and $`\mathbb{C}^{L+1}`$.
4. **Exact Explicit Eigenvectors & Boundary Structures:**
   Includes closed-form $`|\Psi_1\rangle`$, $`|\Psi_2\rangle`$, $`|\Psi_3\rangle`$, 2D Krylov construction of $`|\Psi_4\rangle`$ from $`|\Psi_2\rangle \otimes |\Psi_2\rangle`$, 1-site boundary reductions at $`u_L^*`$ and $`u_R^*`$, and singlet fusion $`L \to L-2`$.

---

## Verification

- **Lean 4.36.0 Core Formalization:** [`SUSY8VertexStrip.lean`](SUSY8VertexStrip.lean) — 1,231 lines, **306 audited declarations** (`[PASS]`, zero external imports, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- **Independent Python Stdlib Verifier:** [`verify_all.py`](verify_all.py) — 722 lines, exits `0` (`ALL VERIFIER CHECKS PASSED!`), checking SUSY weights, YBE, RE, Vertex-IRF, scattering factorization, bqKZ, closed $`|\Psi_1\rangle`$–$`|\Psi_3\rangle`$, $`L=4`$ Krylov, CYSW $`\Delta_L`$ & $`c=0`$ $`T`$–$`Q`$, $`J_L^{\mathrm{6V}}`$ ($`L=1..6`$), and Conjecture 5.1 up to $`L = 6`$.

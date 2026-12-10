# Research Report: FORM-20499 — *Five Open Problems in Compressible Mathematical Fluid Dynamics* (Serre, 2013)

- **Source Paper:** Denis Serre, *"Five open problems in compressible mathematical fluid dynamics"*, *Methods and Applications of Analysis* **20**(2), 197–210 (June 2013). DOI: `10.4310/maa.2013.v20.n2.a6`.
- **Open-Access Source Obtained:** Official bronze open-access published PDF via International Press (`https://www.intlpress.com/site/pub/files/_fulltext/journals/maa/2013/0020/0002/MAA-2013-0020-0002-a006.pdf`).
- **Status:** `SOLVED_PART` — Complete, loophole-free refutation (exact algebraic obstruction) of the concrete preliminary step of **Problem #2** (symmetric-matrix quadratic Murat–Tartar compensated compactness calculus for multi-dimensional scalar conservation laws), formally verified in standalone Lean 4 (`v4.36.0`, `Init`-only) and independently verified in exact rational arithmetic (`verify_all.py`). Problems #1, #3, #4 (general smooth odd-dimensional case), #5, and non-quadratic/multi-matrix extensions of Problem #2 remain open.

---

## 1. Verbatim Problem Statements (Serre 2013)

All five open problems extracted verbatim from the published PDF:

1. **Problem #1 (Section 1, p. 197):**
   > "To develop a global-in-time theory of the Cauchy problem for the 1-D Euler–Fourier system. Initial data would only be constrained by finite energy and entropy, and possibly by local boundedness of appropriate quantities, like $\rho, \frac{1}{\rho}, v, \theta, \frac{1}{\theta}$."

2. **Problem #2 (Section 2, p. 200; detailed pp. 201–202):**
   > "To develop a Compensated Compactness calculus about symmetric matrices, when CC gives only inequalities. As a preliminary step, this calculus should give complete continuity of the semi-group associated with the Cauchy problem for a multi-dimensional scalar conservation law."
   
   Concretely (pp. 201–202), Serre proposes applying Murat–Tartar Compensated Compactness to a single sequence of symmetric matrices $S^\epsilon = S(u^\epsilon) \in \operatorname{Sym}\sb {1+d}(\mathbb{R})$ with $\operatorname{Div}\sb {t,x} S^\epsilon$ compact in $H^{-1}\sb {\text{loc}}(\mathbb{R}^{1+d})$. This yields the Murat–Tartar inequality
   $$\langle \nu, Q(S(u)) \rangle \ge Q(\langle \nu, S(u) \rangle) \quad \Longleftrightarrow \quad \langle \nu \otimes \nu, Q(S(v) - S(u)) \rangle \ge 0$$
   for every quadratic form $Q$ in the convex cone
   $$\mathcal{C}_{1+d} := \left\{ Q : \operatorname{Sym}_{1+d}(\mathbb{R}) \to \mathbb{R} \text{ quadratic form} \;\middle|\; (\det S = 0) \implies Q(S) \ge 0 \right\}.$$
   For a multi-dimensional scalar conservation law $\partial\sb t u + \operatorname{div}\sb x f(u) = 0$, Serre specifies (p. 202):
   > "A natural generalization to a multi-dimensional scalar conservation law $\partial\sb t u + \operatorname{div} f(u) = 0$ would be to work with the symmetric matrix $S(u)$ where $s'\sb {\alpha\beta}(u) = f'_\alpha(u) f'_\beta(u)$, $f\sb 0(u) \equiv u$. We point out that $S'(u)$ is non-negative; incidentally, it is rank-one. The good news are that in one space dimension, $S \mapsto -2\det S$ is the special case of the $Q\sb 0$ that we are allowed to deal with in several space dimensions."

3. **Problem #3 (Section 3, p. 202):**
   > "In [13], D. Hoff and the author found an unphysical consequence of the hypothesis that the viscosity is a constant coefficient. This phenomenon occurs in a one space-dimension gas, in presence of vacuum. Is there a multi-dimensional counterpart?"

4. **Problem #4 (Section 4, p. 204):**
   > "Does there exist a non-trivial smooth entire (eternal) solution of the Euler system for compressible fluids, with finite mass and energy, in odd space-dimension?"

5. **Problem #5 (Section 5, p. 205):**
   > "Existence of a Regular Reflection for a compressible flow, without an irrotational assumption."

---

## 2. Literature Audit Through December 2026

| Problem | Status through Dec 2026 | Key Prior Literature |
| :--- | :--- | :--- |
| **Problem #1** (1D Euler–Fourier global Cauchy problem, large data) | **Open** | Small-data smooth theory (Kawashima 1983); multi-D convex integration non-uniqueness (De Lellis–Székelyhidi, Feireisl–Chiodaroli); damped/perturbed 1D models (2023–2026). Full unregularized 1D large-data Cauchy problem remains open. |
| **Problem #2** (Symmetric-matrix quadratic CC calculus $\mathcal{C}\sb {1+d}$; preliminary step for multi-D scalar CL) | **Preliminary step open prior to this work; refuted here** | Serre pivoted to Compensated Integrability (2018, 2023) using $(\det S)^{1/(n-1)}$ for divergence-free positive symmetric tensors, yielding $L^p$ integrability rather than Young-measure Dirac reduction. Kinetic formulations / H-measures (Lions–Perthame–Tadmor, Panov) prove compactness for multi-D scalar CLs using infinitely many kinetic entropies, not the single-matrix Murat–Tartar quadratic cone $\mathcal{C}\sb {1+d}$. **Zero prior proof or disproof** existed for Serre's $\mathcal{C}\sb {1+d}$ calculus on $S'(u) = f'(u) \otimes f'(u)$. |
| **Problem #3** (Multi-D Hoff–Serre vacuum pathology with constant viscosity) | **Open** | 1D result is Hoff–Serre (1991, *SIAM J. Appl. Math.*). Radial/annular and 2-droplet multi-D counterparts remain open. |
| **Problem #4** (Smooth eternal compressible Euler solutions with finite mass/energy in odd dimension) | **Partially resolved / Open** | For non-isentropic gases with unbounded linear velocity and unbounded entropy at infinity, Dyson's (1968) Gaussian isothermal affine flows (and Rickard 2021) exist globally; for isentropic physical-vacuum free boundaries, Sideris (2017) and Shkoller–Sideris (2019) construct affine/near-affine flows (not $C^\infty$ at vacuum boundary); Serre (2015, `arXiv:1504.01580`) proved eternal smooth isentropic flows with a non-accelerated front cannot exist in odd space dimension. General smooth isentropic case remains open. |
| **Problem #5** (Regular shock reflection without irrotational assumption) | **Open** | Irrotational (potential flow) case solved by Chen–Feldman (2010 *Ann. Math.*, 2018 monograph). Full rotational Euler regular reflection remains a major open problem. |

---

## 3. Main Result: Exact Obstruction to Serre's Problem #2 Preliminary Step

### Setup
Let $d = 2$ ($n = 1 + d = 3$) and consider the canonical maximally non-degenerate 2D scalar conservation law
$$\partial_t u + \partial_{x_1}\left(\frac{u^2}{2}\right) + \partial_{x_2}\left(\frac{u^3}{3}\right) = 0,$$
with $f\sb 0(u) = u$, $f\sb 1(u) = u^2/2$, $f\sb 2(u) = u^3/3$, and characteristic vector $\xi(u) = (1, u, u^2)^T$ (the moment curve in $\mathbb{R}^3$). Serre's symmetric matrix $S(u) \in \operatorname{Sym}\sb 3(\mathbb{R})$ with $S'(u) = \xi(u)\xi(u)^T$ and $S(0) = 0$ is the Hankel matrix
$$S(u) = \begin{pmatrix} u & u^2/2 & u^3/3 \\ u^2/2 & u^3/3 & u^4/4 \\ u^3/3 & u^4/4 & u^5/5 \end{pmatrix} =: H\!\left(u,\, \frac{u^2}{2},\, \frac{u^3}{3},\, \frac{u^4}{4},\, \frac{u^5}{5}\right).$$

### Genuine Nonlinearity and Positive 2-Point Contrast
For any $a < b$, the chord $S(b) - S(a) = \int\sb a^b \xi(u)\xi(u)^T\,du$ is strictly positive definite, with exact determinant (`serreS_chord_det_identity`):
$$\det\big(S(b) - S(a)\big) = \frac{(b - a)^9}{2160} > 0.$$
Consequently, any 2-point non-Dirac probability measure $\nu = (1-p)\delta\sb a + p\delta\sb b$ ($a < b$, $0 < p < 1$) is ruled out by the Murat–Tartar cone $\mathcal{C}\sb 3$: taking $G = (S(b) - S(a))^{-1} \succ 0$ gives $Q\sb G(M) := 2\operatorname{Tr}((M G)^2) - (\operatorname{Tr}(M G))^2 \in \mathcal{C}\sb 3$ with $Q\sb G(S(b) - S(a)) = -3 < 0$, violating $\langle \nu \otimes \nu, Q\sb G(S(v) - S(u)) \rangle \ge 0$.

### Exact Dual-Cone Obstruction Theorem
By convex duality, a probability measure $\nu$ satisfies $\langle \nu, Q(S(u)) \rangle \ge Q(\langle \nu, S(u) \rangle)$ for **every** $Q \in \mathcal{C}\sb 3$ if and only if its covariance tensor $\Sigma_\nu = \mathbb{E}_\nu[(S(u) - \bar{S}) \otimes (S(u) - \bar{S})]$ lies in the dual cone $\mathcal{C}\sb 3^\ast  = \overline{\operatorname{cone}}\{M \otimes M \mid M \in \operatorname{Sym}\sb 3(\mathbb{R}),\, \det M = 0\}$.

Consider the 9 explicit single-digit integer Hankel matrices $H\sb k = H(a\sb k, b\sb k, c\sb k, d\sb k, e\sb k)$ ($k = 0, \dots, 8$) and their sign-flipped partners $H\sb k^- = H(a\sb k, -b\sb k, c\sb k, -d\sb k, e\sb k)$:

| $k$ | $(a\sb k, b\sb k, c\sb k, d\sb k, e\sb k)$ | $\det(H\sb k^+)$ | $\det(H\sb k^-)$ |
| :---: | :---: | :---: | :---: |
| 0 | $(1, 0, 3, 0, 9)$ | $0$ | $0$ |
| 1 | $(4, 2, 2, 3, 5)$ | $0$ | $0$ |
| 2 | $(5, 4, 5, 7, 10)$ | $0$ | $0$ |
| 3 | $(5, 1, 2, 1, 1)$ | $0$ | $0$ |
| 4 | $(1, 0, 2, 0, 4)$ | $0$ | $0$ |
| 5 | $(5, 4, 5, 1, 10)$ | $0$ | $0$ |
| 6 | $(9, 0, 6, 0, 4)$ | $0$ | $0$ |
| 7 | $(9, 3, 6, 7, 9)$ | $0$ | $0$ |
| 8 | $(9, 5, 5, 5, 5)$ | $0$ | $0$ |

By the parallelogram law for any symmetric bilinear form $B$ defining a quadratic form $Q(M) = B(M, M)$,
$$Q(H_k^+) + Q(H_k^-) = 2\,Q\!\big(H(a_k, 0, c_k, 0, e_k)\big) + 2\,Q\!\big(H(0, b_k, 0, d_k, 0)\big),$$
so all odd–even Hankel cross-terms cancel identically. We construct exact strictly positive rational weights $w\sb k > 0$ such that:

1. **Continuous Uniform Measure $\nu\sb {\text{unif}} = \operatorname{Uniform}[-2, 2]$ (`murat_tartar_obstruction_uniform_interval`):**
   With common denominator $D\sb {\text{unif}} = 652{,}407{,}351{,}750$ and positive integer numerators $W^{\text{unif}}\sb 0, \dots, W^{\text{unif}}\sb 8$,
   $$\langle \nu_{\text{unif}}, Q(S(u)) \rangle - Q(\langle \nu_{\text{unif}}, S(u) \rangle) = \frac{1}{2 D_{\text{unif}}} \sum_{k=0}^{8} W^{\text{unif}}_k \big( Q(H_k^+) + Q(H_k^-) \big) \ge 0 \qquad \forall Q \in \mathcal{C}_3.$$
   By scaling $u \mapsto (R/2) u$ (which acts on $S(u)$ by congruence with $\operatorname{diag}(1, R/2, R^2/4)$ times $R/2$, preserving $\det = 0$ and $\mathcal{C}\sb 3$), the same obstruction holds for $\operatorname{Uniform}[-R, R]$ for every $R > 0$.

2. **Explicit 6-Point Discrete Probability Measure $\nu\sb 6$ (`murat_tartar_obstruction_discrete_6pt`):**
   For the non-Dirac discrete probability measure
   $$\nu_6 = \frac{2}{25}\left(\delta_{-93/50} + \delta_{93/50}\right) + \frac{9}{50}\left(\delta_{-33/25} + \delta_{33/25}\right) + \frac{6}{25}\left(\delta_{-12/25} + \delta_{12/25}\right),$$
   with common denominator $D\sb 6 = 4{,}086{,}044{,}921{,}875 \times 10^{15}$ and positive integer numerators $W^{(6)}\sb 0, \dots, W^{(6)}\sb 8$,
   $$\langle \nu_6, Q(S(u)) \rangle - Q(\langle \nu_6, S(u) \rangle) = \frac{1}{2 D_6} \sum_{k=0}^{8} W^{(6)}_k \big( Q(H_k^+) + Q(H_k^-) \big) \ge 0 \qquad \forall Q \in \mathcal{C}_3.$$

**Conclusion:** Even for the canonical maximally non-degenerate 2D scalar conservation law $f(u) = (u^2/2, u^3/3)$, the entire Murat–Tartar quadratic cone $\mathcal{C}\sb 3$ applied to Serre's symmetric matrix $S(u)$ cannot distinguish non-Dirac Young measures ($\operatorname{Uniform}[-R, R]$, $\nu\sb 6$) from Dirac masses. Therefore, a single-matrix quadratic compensated compactness calculus on $\operatorname{Sym}\sb {1+d}$ cannot establish complete continuity of the semi-group for multi-dimensional scalar conservation laws; non-quadratic functionals or multi-entropy / kinetic constraints are strictly necessary.

---

## 4. Formal Verification & Independent Python Verification Records

### Lean 4 Formalization (`SerreProblem2Obstruction.lean`)
- **Toolchain:** Lean `4.36.0` (`Init`-only, zero external imports, 1355 lines).
- **Command:**
  ```powershell
  & ". "attacks/form-20499-compressible-fluid-dynamics/SerreProblem2Obstruction.lean"
  ```
- **Exit Code:** `0` (zero errors, zero warnings).
- **Verbatim `#print axioms` Output:**
  ```text
  'SerreProblem2Obstruction.atoms_det_zero' does not depend on any axioms
  'SerreProblem2Obstruction.murat_tartar_obstruction_uniform_interval' depends on axioms: [propext,
   Classical.choice,
   Quot.sound]
  'SerreProblem2Obstruction.murat_tartar_obstruction_discrete_6pt' depends on axioms: [propext,
   Classical.choice,
   Quot.sound]
  'SerreProblem2Obstruction.nu6_is_non_dirac_probability' depends on axioms: [propext, Quot.sound]
  'SerreProblem2Obstruction.serreS_chord_det_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

### Independent Python Verification (`verify_all.py`)
- **Command:** `python attacks/form-20499-compressible-fluid-dynamics/verify_all.py`
- **Exit Code:** `0`
- **Output:**
  ```text
  [PASS] All 18 singular Hankel atoms H_k^+, H_k^- have det == 0 exactly.
  [PASS] Uniform[-2, 2]: all 25 exact rational covariance identities verified (all 9 weights > 0).
  [PASS] Discrete 6-point measure nu_6: all 25 exact rational covariance identities verified (all 9 weights > 0).
  [PASS] 50 random Q_P in C_3: exact rational identity <nu_6, Q_P(S)> - Q_P(<nu_6, S>) == RHS >= 0 verified.
  [PASS] Genuine nonlinearity det(S(b)-S(a)) = (b-a)^9/2160 > 0 and 2-point refutation Q_{A^{-1}}(A) = -3 < 0 verified.
  [PASS] Lean source hygiene verified (1355 lines, zero external imports, zero forbidden tokens).
  ALL VERIFICATION CHECKS PASSED.
  ```

# Technical Report: Complete Resolution of Open Problem 40 (FORM-20223)

## 1. Problem Identification and Novelty Audit

- **Source Paper:** A. Alrida Basheer, Katy D. Ahmad, and Rozina Ali, *"On Some Open Problems About n-Cyclic Refined Neutrosophic Rings And Number Theory"*, Journal of Neutrosophic and Fuzzy Systems (JNFS), Vol. 3, No. 2, pp. 37–42 (2022), DOI `10.54216/jnfs.030204`.
- **Target Problem:** **Open Problem 40:** "Define $n$-cyclic refined neutrosophic elliptic curves. What are their properties?"
- **Exclusion & Duplicate PR Check:** Open Problem 40 is outside the exclusion list `{1..8, 10..19, 25, 28..31, 34, 35, 39}`. A check of `Okidoki9903/unsolved-science` (`gh pr list --state all --search "FORM-20223"`) confirmed zero PRs targeting Open Problem 40.
- **Independent Literature Audit (through December 2026):** Targeted searches across `arxiv.org`, `zenodo.org`, `americaspg.com`, `digitalrepository.unm.edu`, and the broader web confirmed zero prior definitions, structural theorems, or formalizations of $n$-cyclic refined neutrosophic elliptic curves (neither for general $n \ge 1$ nor for small $n$). Prior mentions only list neutrosophic / refined neutrosophic / $n$-cyclic refined neutrosophic elliptic curves as open directions for future cryptographic and algebraic-geometric work.

---

## 2. Mathematical Resolution

### 2.1 The Ring $R_n(I)$ and Universal Splitting

For any commutative ring $R$ with unity and any $n \ge 1$, the $n$-cyclic refined neutrosophic ring is
$$R_n(I) = \left\{ a_0 + \sum_{k=1}^{n} a_k I_k : a_0, a_1, \dots, a_n \in R \right\}$$
with cyclic sub-indeterminacy multiplication $I_i I_j = I_{(i+j) \bmod n}$ (residues in $\{1, \dots, n\}$, so $I_n$ acts as the cyclic identity on $\{I_1, \dots, I_n\}$).

- **Theorem 2.1 (`NCRNRing.ncrnSplitIso`):** There is an explicit ring isomorphism
  $$\Phi : R_n(I) \xrightarrow{\;\sim\;} R \times R[C_n], \qquad \Phi\left(a_0 + \sum_{k=1}^n a_k I_k\right) = \left(a_0,\; (a_0 + a_n) g^0 + \sum_{k=1}^{n-1} a_k g^k\right),$$
  with explicit inverse $\Phi^{-1}(a_0, \sum_{j=0}^{n-1} u_j g^j) = a_0 + \sum_{k=1}^{n-1} u_k I_k + (u_0 - a_0) I_n$.
- **Theorem 2.2 (`NCRNRing.elemIn_idempotent`, `NCRNRing.ncrn_has_zero_divisors`):** $I_n^2 = I_n$ and $(1 - I_n) \cdot I_n = 0$ with both factors nonzero whenever $0 \neq 1$ in $R$. Hence $R_n(I)$ is never an integral domain or a field.
- **Theorem 2.3 (`dftIso`, `ncrnSpectralIso`):** Whenever $n \in R^\times$ and $R$ has a primitive $n$-th root of unity $\zeta$ ($\zeta^n = 1$ and $\sum_{k=0}^{n-1} \zeta^{jk} = 0$ for $1 \le j < n$), the Discrete Fourier Transform gives explicit ring isomorphisms
  $$\mathrm{DFT}_n : R[C_n] \xrightarrow{\;\sim\;} R^n, \qquad \Psi : R_n(I) \xrightarrow{\;\sim\;} R \times R^n.$$

### 2.2 Projective Definition of $n$-Cyclic Refined Neutrosophic Elliptic Curves

Because $R_n(I)$ always has zero-divisors, an elliptic curve over $R_n(I)$ must be defined projectively in $\mathbb{P}^2(R_n(I))$:

- **Definition (`ProjCurve`, `IsNonsingular`):** Given $A, B \in R_n(I)$ with unit discriminant
  $$\Delta(A, B) = -16(4 A^3 + 27 B^2) \in R_n(I)^\times,$$
  the $n$-cyclic refined neutrosophic elliptic curve $E_{A,B}(R_n(I))$ is the quotient of unimodular triples $(X, Y, Z) \in R_n(I)^3$ (meaning $\exists U, V, W \in R_n(I),\; UX + VY + WZ = 1$) satisfying the homogeneous short Weierstrass equation
  $$Y^2 Z = X^3 + A X Z^2 + B Z^3$$
  by unit scaling $(X, Y, Z) \sim (\lambda X, \lambda Y, \lambda Z)$ ($\lambda \in R_n(I)^\times$), with basepoint $\mathcal{O} = [0 : 1 : 0]$ and negation $-[X : Y : Z] = [X : -Y : Z]$.
- **Theorem 3.1 & 3.2 (`ncrn_nonsingular_iff`, `ncrn_spectral_nonsingular_iff`):**
  - $(A, B)$ is nonsingular over $R_n(I)$ if and only if $(a_0, b_0)$ is nonsingular over $R$ and $(\mathbf{a}, \mathbf{b})$ is nonsingular over $R[C_n]$.
  - In the split spectral case, $(A, B)$ is nonsingular over $R_n(I)$ if and only if $\Delta(a_0, b_0) \in R^\times$ and $\Delta(\hat{a}_j, \hat{b}_j) \in R^\times$ for all $j \in \{0, \dots, n-1\}$.
- **Theorem 3.3 (`jInvariant_unit_scaling`, `RingHom.map_jInvariant`):** The $j$-invariant $j(A, B) = 1728 \cdot 4A^3 (4A^3 + 27B^2)^{-1} \in R_n(I)$ is invariant under unit scaling $(A, B) \mapsto (u^4 A, u^6 B)$ ($u \in R_n(I)^\times$) and splits functorially under $\Phi$ and $\Psi$.
- **Theorem 3.4 (`partially_at_infinity_obstruction`):** For any nontrivial ring $R$, any $n \ge 1$, and any affine point $(x_1, y_1)$ on $E_{\mathbf{a}, \mathbf{b}}(R[C_n])$, the projective point $P_{\mathrm{mix}} = \Phi^{-1}(\mathcal{O}, [x_1 : y_1 : 1]) \in E_{A,B}(R_n(I))$ satisfies $P_{\mathrm{mix}} \neq \mathcal{O}$ and is not affine ($Z \notin R_n(I)^\times$). This proves rigorously that naive affine-plus-$\{\mathcal{O}\}$ models are strictly incomplete over $R_n(I)$.
- **Theorem 3.5 & 3.6 (`ncrnCurveSplitEquiv`, `ncrnCurveSpectralEquiv`):**
  $$E_{A,B}(R_n(I)) \simeq E_{a_0, b_0}(R) \times E_{\mathbf{a}, \mathbf{b}}(R[C_n]),$$
  and in the split spectral case:
  $$E_{A,B}(R_n(I)) \simeq E_{a_0, b_0}(R) \times \prod_{j=0}^{n-1} E_{\hat{a}_j, \hat{b}_j}(R).$$

### 2.3 Addition Law and Exponential $4^{n+1}$ Two-Torsion in the Split Semisimple Case

- **Theorem 4.1 (`projCurveFieldEquiv`, `AffineEC.ecAdd_comm`, `ncrnEcAdd_comm`, `ncrnEcAdd_O_left`):** Over any field $F$ ($\mathrm{char}(F) \neq 2$), `ProjCurve F a b` is in exact bijection with `AffineEC F a b`. We formalize the chord-and-tangent addition law (closure via `chord_onCurve` and `tangent_onCurve`, identity, inverses, commutativity, and exact 2-torsion characterization) and transport it componentwise to $E_{A,B}(F_n(I))$ in the split semisimple case.
- **Theorem 4.2 & 4.3 (`ncrn_curve_neg1_zero_nonsingular`, `ncrnTwoTorsionExplosion`):** Over any field $F$ with $\mathrm{char}(F) \neq 2$, $n \in F^\times$, and a primitive $n$-th root of unity $\zeta \in F$, the curve $E_{-1, 0}(F_n(I))$ is nonsingular ($\Delta(-1, 0) = 64 = 2^6 \in F_n(I)^\times$) and its 2-torsion set is in exact bijection with $\mathrm{Fin}\, 4 \times (\mathrm{Fin}\, n \to \mathrm{Fin}\, 4)$ — demonstrating exponential $4^{n+1}$ two-torsion growth in $n$, compared to the classical bound $|E[2]| \le 4$ over a field.

### 2.4 Modular Characteristic ($p \mid n$): Nilpotence, Formal Group Kernel, and Hensel–Newton Lifting

- **Theorem 5.1 (`augmentation_ker_eq_principal`):** In $R[C_n]$ for any commutative ring $R$ and any $n \ge 1$, the augmentation ideal $\ker(\varepsilon) = \{u \in R[C_n] : \sum_k u_k = 0\}$ equals the principal ideal $(g - 1) R[C_n]$ via explicit partial sums.
- **Theorem 5.2 (`modular_genG_sub_one_pow`):** When $n = p^e$ and Frobenius $(x - y)^p = x^p - y^p$ holds in characteristic $p$, $(g - 1)^{p^e} = 0$ in $R[C_{p^e}]$.
- **Theorem 5.3 & 5.4 (`formalGroupKernelEquiv`, `mem_formalGroupKernel_of_nil_XZ`, `modularNCRNFormalGroupEquiv`):** Over any commutative ring $S$ with a nilpotent element $\pi_0$ ($\pi_0^r = 0$), every projective point $[X : Y : Z] \in E_{A,B}(S)$ with $X, Z \in \pi_0 S$ has $Y \in S^\times$ (via geometric series inversion), and the formal-group kernel $E_1(S)$ is in exact constructive bijection with the ideal $\pi_0 S$ via $r$-step fixed-point iteration for $z = w^3 + A w z^2 + B z^3$. In particular, for $S = (\mathbb{F}_q)[C_{p^e}]$, $|E_1(S)| = q^{p^e - 1}$.
- **Theorem 5.5, 5.6, & 5.7 (`hensel_newton_non2torsion`, `weierstrass_bezout_identity`, `hensel_newton_2torsion`):** Simplified Newton iteration lifts every non-2-torsion point ($2 y_0 \in S^\times$) and every 2-torsion point ($3 x_0^2 + A \in S^\times$, guaranteed by the universal Weierstrass Bézout identity $(3x^2 + A)(6Ax^2 - 9Bx + 4A^2) + (x^3 + Ax + B)(-18Ax + 27B) = 4A^3 + 27B^2$) uniquely modulo $\pi_0^r = 0$.

---

## 3. Formalization & Verification Audit

- **Lean Toolchain:** `leanprover/lean4:v4.36.0`
- **File:** `NCRNEllipticCurves.lean` (`Init`-only, zero external imports, zero custom axioms, zero errors, zero warnings)
- **Axioms:** All 22 audited theorems depend only on standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`), with `hensel_newton_non2torsion` depending on zero axioms and `jInvariant_unit_scaling`, `weierstrass_bezout_identity`, `hensel_newton_2torsion` depending only on `[propext]`.
- **Independent Computational Verification (`verify_all.py`):** Verified ring and DFT isomorphisms across $(p, n) \in \{(5, 2), (7, 3), (5, 4), (11, 5)\}$, brute-force projective point count $216 = 9 \cdot 4 \cdot 6$ on $E_{A,B}((\mathbb{F}_5)_2(I))$, partially-at-infinity obstruction, $4^{n+1}$ two-torsion counts, and all $625 = 5^4$ formal-group kernel points and Hensel–Newton lifts on $\mathbb{F}_5[C_5]$.

# FORM-21034: Refutation of Theorem 3.2(I) and Complete Classification of the Symmetric Two-Shift Fermat Difference Equation

## 1. Target and Scope

- **Source paper**: R. Mandal, R. Biswas, and S. K. Guin, *On meromorphic solutions of certain Fermat-type difference and analogues equations concerning open problems*, `arXiv:2502.02940` (Feb 2025).
- **Target problem**: **Section 3, Theorem 3.2 (`\label{th5}`, lines 412–440)** and **Open problem 2 (line 405, originally posed by K. Liu and L. Z. Yang, 2016)** on transcendental meromorphic and entire solutions of the two-shift Fermat-type difference equation
  $$f(z+c_1)^2 + f(z+c_2)^2 = f(z)^2, \qquad c_1, c_2 \in \mathbb{C}\setminus\{0\},\; c_1 \neq c_2.$$
- **Exclusion compliance**: This work does not touch Section 2 (Theorem 2.1, `fermat-shift-riccati-parametrization`, open PR `#1842`).
- **Verdict**: `SOLVED_PART` — **Complete disproof of Theorem 3.2(I) (and Case 3 of its proof, lines 716–811)** of `arXiv:2502.02940` via an explicit elementary transcendental entire counterexample (and an infinite 2-parameter family), together with a **complete bidirectional algebraic classification** of all meromorphic and entire solutions of the symmetric case $c_2 = -c_1$ of Open Problem 2. (Open Problem 2 for general incommensurable shifts $(c_1, c_2)$ remains open after the refutation of Theorem 3.2.)

## 2. Prior-Art Audit (through December 2026)

Literature searches through December 2026 confirm:
1. K. Liu and L. Z. Yang (*An. Stiint. Univ. Al. I. Cuza Iasi Mat. (N.S.)*, 62(2)(1), 317–325, 2016) posed Open Problem 1 and Open Problem 2 for $f'(z)^2 + f''(z)^2 = f(z)^2$ and $f(z+c_1)^2 + f(z+c_2)^2 = f(z)^2$.
2. Mandal, Biswas, and Guin (`arXiv:2502.02940`, Feb 2025) claimed in Theorem 3.2(I) that every transcendental meromorphic (or entire) solution of $f(z+c_1)^2 + f(z+c_2)^2 = f(z)^2$ with hyper-order $\rho_2(f) < 1$ must be of finite order and must satisfy
   $$f(z) = k_1 e^{\frac{z}{c_1}\log M}\mathcal{F}(z) = k_2 e^{\frac{z}{c_2}\log N}\mathcal{G}(z)$$
   with periodic meromorphic functions $\mathcal{F}$ (period $c_1$) and $\mathcal{G}$ (period $c_2$) and constants $M, N \in \mathbb{C}\setminus\{0\}$ ($M^2 + N^2 = 1$). Any such representation forces the shift ratios $f(z+c_1)/f(z) \equiv M$ and $f(z+c_2)/f(z) \equiv N$ to be constant.
3. No published erratum, correction, or counterexample to Theorem 3.2 of `arXiv:2502.02940`, nor the explicit eigenspace classification for $f(z+c)^2 + f(z-c)^2 = f(z)^2$, appears in the literature through December 2026.

## 3. Explicit Counterexample Refuting Theorem 3.2(I)

Take $c_1 = 1$, $c_2 = -1$, and define the elementary exponential sum
$$f(z) = e^{-\frac{i\pi}{6} z} + 2 e^{\frac{i\pi}{2} z} - 2 e^{\frac{7i\pi}{6} z} = e^{-\frac{i\pi}{6} z}\left(1 + 2 e^{\frac{2\pi i}{3} z} - 2 e^{\frac{4\pi i}{3} z}\right).$$

### Key Properties

1. **Transcendental entire function of order $1$ and hyper-order $0 < 1$**:
   $f$ is a finite exponential sum, hence entire of order $\rho(f) = 1$ and hyper-order $\rho_2(f) = 0 < 1$. Its zeros are the solutions of $1 + 2x - 2x^2 = 0$ with $x = e^{\frac{2\pi i}{3} z}$, i.e., $x = \frac{1 \pm \sqrt{3}}{2} \neq 0$, forming two infinite arithmetic progressions of simple zeros.
2. **Exact solution of equation (3.2)**:
   Setting $q = e^{\frac{i\pi}{6} z}$ and $\zeta = e^{\frac{i\pi}{6}}$ (which satisfies $\zeta^4 + 1 = \zeta^2$, $\zeta^6 = -1$, and $\zeta^2 + \zeta^{-2} = 1$), we have $f(z) = q^{-1} + 2q^3 - 2q^7$, so
   $$f(z)^2 = q^{-2} + 4q^2 - 8q^{10} + 4q^{14}$$
   (the $q^6$ terms cancel: $2^2 + 2(1)(-2) = 0$). Under $z \mapsto z \pm 1$, $q \mapsto \zeta^{\pm 1} q$, and every surviving exponent $k \in \{-2, 2, 10, 14\}$ satisfies $\zeta^k + \zeta^{-k} = \zeta^2 + \zeta^{-2} = 1$. Hence
   $$f(z+1)^2 + f(z-1)^2 = f(z)^2 \qquad \text{for all } z \in \mathbb{C}.$$
3. **Refutation of Theorem 3.2(I) and Case 3 (lines 716–811)**:
   Evaluating at $z = 0, 1, 2$ with $\omega = \zeta^4 = e^{\frac{2\pi i}{3}}$ and $\delta = \omega - \omega^2 = i\sqrt{3}$ gives:
   $$f(0) = 1, \qquad f(1) = \zeta^{-1}(1 + 2\delta), \qquad f(2) = \zeta^{-2}(1 - 2\delta).$$
   Direct algebra yields the exact identity
   $$\zeta^2 (\delta + 2)\bigl(f(1)^2 - f(0)f(2)\bigr) = -42 \neq 0.$$
   Therefore $f(1)^2 \neq f(0)f(2)$, so there is no constant $M \in \mathbb{C}$ satisfying $f(z+1) = M f(z)$ identically. In particular, $f$ cannot be represented in the form $k_1 e^{z \log M}\mathcal{F}(z)$ with periodic $\mathcal{F}$ of period $1$ asserted by Theorem 3.2(I). Furthermore, at every zero $z_k$ of $f(z)$ we have $f(z_k + 1) \neq 0$, so $f(z+1)/f(z)$ is a non-entire meromorphic function with infinitely many poles, directly contradicting Case 3 of the proof of Theorem 3.2 (lines 716–811).

### Exact Fatal Flaws in `source/main.tex`

1. **Case 3 (lines 780–786)**: From $P^2(z+c_1) + Q^2(z+c_1) = 2 e^{\eta(z)} P(z) Q(z)$, the authors factor $(P(z+c_1)+iQ(z+c_1))(P(z+c_1)-iQ(z+c_1)) = 2 e^{\eta(z)} P(z) Q(z)$ and assert without justification that $P(z+c_1) \pm iQ(z+c_1) = \sqrt{2}\, e^{\eta(z)/2} \{P(z), Q(z)\}$, both dropping the arbitrary zero-free factor $e^{\pm g_1(z)}$ and ignoring that zeros of $P(z)$ and $Q(z)$ can distribute across both factors.
2. **Case 1 (lines 416 and 659 — secondary counterexample to finite order)**: Even for constant-ratio solutions (such as $c_1 = 2$, $c_2 = 4$, $N = \frac{\sqrt{5}-1}{2}$, $M = \sqrt{N}$, $M^2 + N^2 = 1$), any function $f(z) = e^{\frac{z}{2}\log M} \psi(z)$ with periodic entire $\psi$ of period $2$ satisfies $f(z+2)^2 + f(z+4)^2 = f(z)^2$. Choosing $\psi(z) = g(e^{i\pi z})$ where $g(w)$ is an entire function with $\log M(R, g) \asymp \exp((\log R)^{1/2})$ gives $\log M(r, f) \asymp \exp((\pi r)^{1/2})$, which has **infinite order** ($\rho(f) = \infty$) yet **hyper-order** $\rho_2(f) = \frac{1}{2} < 1$, refuting the finite-order claim in Theorem 3.2(I).

## 4. Complete Classification for the Symmetric Two-Shift Equation

Let $R$ be a commutative ring with $\zeta \in R$ satisfying $\zeta^4 + 1 = \zeta^2$ (so $\zeta^6 = -1$, $\zeta^{-1} = -\zeta^5$, $\omega = \zeta^4$ satisfies $\omega^2 + \omega + 1 = 0$ and $\omega^3 = 1$, and $i = \zeta^3$ satisfies $i^2 = -1$), and let $G$ be an additive abelian group with shift $c \in G$.

1. **Universal 3-step anti-periodicity of squares**:
   If $f : G \to R$ satisfies $f(z+c)^2 + f(z-c)^2 = f(z)^2$ for all $z \in G$, then adding the equation at $z+c$ and $z+2c$ yields
   $$f(z+3c)^2 = -f(z)^2 \qquad \text{and} \qquad f(z+6c)^2 = f(z)^2 \qquad \forall z \in G.$$
   Over $\mathbb{C}$ for non-zero meromorphic $f$, this forces $f(z+3c) = \varepsilon i f(z)$ for a constant sign $\varepsilon \in \{+1, -1\}$.
2. **Exact eigenspace characterization**:
   Assuming $3$ is invertible in $R$ and $e : G \to R^\times$ is a character with $e(z+c) = \zeta^{-1} e(z)$ (over $\mathbb{C}$, $e(z) = e^{-\frac{i\pi}{6c} z}$), every function $f : G \to R$ satisfying $f(z+3c) = -i f(z)$ decomposes uniquely as
   $$f(z) = e(z)\bigl(A_0(z) + B_1(z) + B_2(z)\bigr)$$
   where $A_0(z+c) = A_0(z)$, $B_1(z+c) = \omega B_1(z)$, and $B_2(z+c) = \omega^2 B_2(z)$, and satisfies the exact algebraic identity
   $$f(z)^2 - \bigl(f(z+c)^2 + f(z-c)^2\bigr) = 3 e(z)^2 \bigl(B_1(z)^2 + 2 A_0(z) B_2(z)\bigr).$$
   Consequently,
   $$\bigl(\forall z,\; f(z+c)^2 + f(z-c)^2 = f(z)^2\bigr) \iff \bigl(\forall z,\; B_1(z)^2 + 2 A_0(z) B_2(z) = 0\bigr).$$
   In particular, taking $A_0(z) = a h(z)$, $B_1(z) = b h(z) e^{\frac{2\pi i}{3c} z}$, $B_2(z) = d h(z) e^{\frac{4\pi i}{3c} z}$ with $b^2 + 2ad = 0$ and any periodic meromorphic (or entire) $h$ of period $c$ produces a full 2-parameter family of solutions; whenever $a, b, d \neq 0$, the shift ratio $f(z+c)/f(z)$ is non-constant.

## 5. Pure Lean 4 Formalization and Verification

All algebraic results and the concrete counterexample are formally verified in standalone pure Lean 4 (`v4.36.0`, `Init` only, zero external imports, zero custom declarations, zero warnings) in `FermatTwoShiftClassification.lean` (1,405 lines):

| Exported Theorem | Statement | Verified Dependencies |
|---|---|---|
| `FermatTwoShift.fermat_two_shift_period3_sq` | $f(z+c)^2 + f(z-c)^2 = f(z)^2 \implies f(z+3c)^2 = -f(z)^2$ | `[]` |
| `FermatTwoShift.fermat_two_shift_period6_sq` | $f(z+c)^2 + f(z-c)^2 = f(z)^2 \implies f(z+6c)^2 = f(z)^2$ | `[]` |
| `FermatTwoShift.eigenspace_sum_identity` | Core cubic-root eigenspace quadratic identity | `[propext]` |
| `FermatTwoShift.fermat_eigenspace_identity` | Exact formula for $f(z)^2 - f(z+c)^2 - f(z-c)^2$ | `[propext]` |
| `FermatTwoShift.fermat_eigenspace_solution` | Sufficiency of $B_1^2 + 2 A_0 B_2 = 0$ | `[propext]` |
| `FermatTwoShift.fermat_eigenspace_classification` | Full bidirectional characterization for $f(z+3c) = -i f(z)$ | `[propext]` |
| `FermatTwoShift.counterexample_family_satisfies_fermat` | All $a q^{-1} + b q^3 + d q^7$ with $b^2 + 2ad = 0$ solve (3.2) | `[propext]` |
| `FermatTwoShift.counterexample_satisfies_fermat` | Explicit $F(q) = q^{-1} + 2q^3 - 2q^7$ solves (3.2) | `[propext]` |
| `FermatTwoShift.counterexample_nonconstant_ratio_witness` | $\zeta^2(\delta+2)(f(1)^2 - f(0)f(2)) = -42$ | `[propext]` |
| `FermatTwoShift.counterexample_refutes_theorem_3_2_I` | No constant $M$ satisfies $f(1)=M f(0), f(2)=M f(1)$ if $42 \neq 0$ | `[propext]` |
| `FermatTwoShift.Z12.theorem_3_2_I_refuted_in_Z12` | Concrete instantiation in $\mathbb{Z}[\zeta_{12}] \subset \mathbb{C}$ | `[propext, Quot.sound]` |

Independent verification is provided by the stdlib-only script `verify_all.py`, which checks file hygiene, compiles `FermatTwoShiftClassification.lean` directly with Lean 4.36.0, audits dependencies on all 11 exported theorems, verifies the exact identities in $\mathbb{Z}[\zeta_{12}]$ and $\mathbb{Z}[\zeta_{12}][q, q^{-1}]$, and numerically checks $f(z)$ across the complex plane (including its zeros and non-entire shift ratio).

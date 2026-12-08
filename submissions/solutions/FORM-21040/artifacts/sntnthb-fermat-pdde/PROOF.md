# Refutation of Claimed Theorems and Gap-Free Resolution for FORM-21040 (`arXiv:2412.19338`)

## 1. Executive Summary

We audited `arXiv:2412.19338` (*Solutions for certain Fermat-type PDDEs concerning an open problem of Xu and Wang*, December 2024) and checked the literature through December 2026 (zero prior errata, corrections, or refutations found; the preprint remains at v1).

Our investigation establishes two complementary results:

1. **Complete Refutation of All Five Main Claimed Results as Stated (Formalized in Lean 4):**
   Every main theorem and corollary in Section 2 of `arXiv:2412.19338` — namely **Theorem 2.1** (`main.tex`, lines 322, 326–333), **Theorem 2.2** (lines 343, 348–358), **Corollary 2.1** (lines 360–364), **Theorem 2.3** (lines 344, 379–385), and **Corollary 2.2** (lines 387–391) — is stated for equations containing the difference operator $\Delta(f) = f(z+c) - f(z)$ (explicitly defined at line 152). All five results are **false as stated**: we construct explicit order 1 transcendental entire counterexamples on $\mathbb{C}^n$ ($n \ge 2$) for all claimed exponent regimes. In addition, the authors' proof of Theorem 2.2 contains an explicit algebraic contradiction at lines 572–574 ($1 - 2P = 2 \ne 1$ when $P = -1/2$), and their claimed $m_1 = 2$ solution formulas fail to satisfy the stated difference equations.
2. **Audit and Gap-Free Analytic Resolution of Xu–Wang Open Problem 1.1 (Shift Equations):**
   Even when $\Delta(f)$ is replaced by the shift $f(z+c)$ to match Open Problem 1.1 (line 301, from Xu and Wang 2020), the proofs of Theorem 2.2 (lines 563–565) and Theorem 2.3 (lines 631–633) for $m_1 \ge 3$ contain a fatal Nevanlinna-theory gap: they deduce from $T(r, H) = S(r, f)$ that $H$ must be a polynomial, which is false for general finite-order entire functions. Furthermore, the $\tau \ne 0$ restriction in Corollary 2.1 (line 362) omits valid shift solutions (explicitly refuted on $\mathbb{C}^3$ with $\tau = 0$). We provide a short, complete, gap-free Nevanlinna-theoretic proof of nonexistence for $m_1 \ge 3$ in the shift equations (1.4) and (1.5).

---

## 2. Explicit Counterexamples to Theorems 2.1–2.3 and Corollaries 2.1–2.2

Throughout `main.tex`, line 152 defines the difference operator for $c \in \mathbb{C}^n \setminus \{0\}$ by

$$
\Delta(f)(z) = f(z+c) - f(z).
$$

### 2.1 Refutation of Theorem 2.1 (Equation (2.2), lines 322 & 326–333)

**Claimed Theorem 2.1:** For distinct $m_1, m_2 \in \mathbb{N}$ with $m_2 > m_1$ or $m_1 > m_2 \ge 2$, the equation

$$
G^{m_1}(z) + \alpha(z)(\Delta(f))^{m_2} = \beta(z)
$$

has no finite-order transcendental meromorphic solution $f$ on $\mathbb{C}^n$ with $N(r, f) = S(r, f)$, where $G(z) = \sum_{m=1}^n \sum_{\lvert I \rvert = m} a_I(z)\partial^I f(z)$ and $\alpha, \beta \not\equiv 0$ are small functions of $f$.

**Counterexample Family A (all distinct $(m_1, m_2) \in \mathbb{N}^2$, every $n \ge 2$):**
Take $G(z) = \frac{\partial f}{\partial z_1}$, $c = (1, 1, 0, \dots, 0) \in \mathbb{C}^n \setminus \{0\}$, $\alpha(z) \equiv 1$, $\beta(z) \equiv 2$, and

$$
f(z_1, \dots, z_n) = z_1 + e^{2\pi i z_2}.
$$

Then $f$ is transcendental entire of order $\rho(f) = 1$, with $N(r, f) = 0 = S(r, f)$, $G(z) \equiv 1 \not\equiv 0$, $\Delta(f) \equiv 1 \not\equiv 0$, and

$$
G(z)^{m_1} + \alpha(z)(\Delta(f))^{m_2} = 1^{m_1} + 1 \cdot 1^{m_2} = 2 = \beta(z).
$$

This refutes both regimes $m_2 > m_1$ and $m_1 > m_2 \ge 2$.

**Counterexample Family B ($m_1 = 1 < m_2$, both $G(z)$ and $\Delta(f)$ transcendental entire):**
For any integer $m_2 \ge 2$, let $c = (0, 2\pi i / m_2, 0, \dots, 0) \in \mathbb{C}^n \setminus \{0\}$ and $\zeta = e^{2\pi i / m_2} \ne 1$. Take $G(z) = \frac{\partial f}{\partial z_1}$, $\alpha \equiv 1$, $\beta \equiv 1$, and

$$
f(z_1, \dots, z_n) = z_1\left(1 - (\zeta - 1)^{m_2} e^{m_2 z_2}\right) + e^{z_2}.
$$

Then $G(z) = 1 - (\zeta - 1)^{m_2} e^{m_2 z_2}$ and $\Delta(f) = (\zeta - 1) e^{z_2}$ are both transcendental entire functions of order $1$, and

$$
G(z)^1 + (\Delta(f))^{m_2} = 1 - (\zeta - 1)^{m_2} e^{m_2 z_2} + (\zeta - 1)^{m_2} e^{m_2 z_2} = 1.
$$

In particular, when $m_2 = 2k$ ($k \ge 1$), $\zeta = -1$ and $f(z) = z_1(1 - 2^{2k} e^{2k z_2}) + e^{z_2}$ has purely rational coefficients.

### 2.2 Refutation of Theorem 2.2 & Corollary 2.1 (Equation (2.3), lines 343 & 348–364)

**Claimed Theorem 2.2 / Corollary 2.1:** For

$$
\left(\frac{\partial f(z)}{\partial z_1}\right)^{m_1} + \Delta(f) = \varphi(z_2, \dots, z_n)
$$

(with $\varphi \equiv 1$ in Corollary 2.1), no finite-order transcendental entire solution exists for $m_1 \ge 3$, and for $m_1 = 2$ every solution has form (I) or (II) (both containing $-\frac{1}{4} z_1^2$).

**Counterexample (every $n \ge 2$, every $m_1 \ge 2$, $\varphi \equiv 1$):**
Take $c = (1, 1, 0, \dots, 0) \in \mathbb{C}^n \setminus \{0\}$ and

$$
f(z_1, \dots, z_n) = \frac{1}{2} z_1 + \left(\frac{1}{2} - \frac{1}{2^{m_1}}\right) z_2 + e^{2\pi i z_2}.
$$

Then $f$ is transcendental entire of order $\rho(f) = 1$, $\frac{\partial f}{\partial z_1} \equiv \frac{1}{2} \ne 0$, $\Delta(f) \equiv 1 - \frac{1}{2^{m_1}} \ne 0$, and

$$
\left(\frac{\partial f}{\partial z_1}\right)^{m_1} + \Delta(f) = \frac{1}{2^{m_1}} + \left(1 - \frac{1}{2^{m_1}}\right) = 1.
$$

This refutes the nonexistence claim for all $m_1 \ge 3$, and for $m_1 = 2$ yields $f(z) = \frac{1}{2} z_1 + \frac{1}{4} z_2 + e^{2\pi i z_2}$, which has zero quadratic term in $z_1$ and therefore does not belong to forms (I) or (II). Moreover, the authors' own Example 2.4 (lines 377–378) satisfies $(\partial_{z_1} f)^2 + f(z+c) = 1$ rather than $(\partial_{z_1} f)^2 + \Delta(f) = 1$.

**Proof Error at Lines 572–574:** In the proof of Theorem 2.2, lines 554–572 differentiate $\Delta(f) = f(z+c) - f(z)$ to obtain $F(z+c)/F(z) = 1 - 2P(z)$, and line 574 claims $P(z) \equiv -1/2$ makes the ratio equal to $1$. In fact, $1 - 2(-1/2) = 2 \ne 1$. At line 583, the term $-f(z)$ in $\Delta(f)$ is silently dropped.

### 2.3 Refutation of Theorem 2.3 & Corollary 2.2 (Equation (2.4), lines 344 & 379–391)

**Claimed Theorem 2.3 / Corollary 2.2:** For

$$
\left(\frac{\partial f(z)}{\partial z_1} + \frac{\partial f(z)}{\partial z_2}\right)^{m_1} + \Delta(f) = \varphi(z_3, \dots, z_n)
$$

(with $\varphi \equiv 1$ in Corollary 2.2), no finite-order transcendental entire solution exists for $m_1 \ge 3$, and for $m_1 = 2$ every solution has form (I) or (II).

**Counterexample (every $n \ge 2$, every $m_1 \ge 2$, $\varphi \equiv 1$):**
Take $c = (2, 1, 0, \dots, 0) \in \mathbb{C}^n \setminus \{0\}$ and

$$
f(z_1, \dots, z_n) = \frac{1}{2} z_1 + \frac{1}{2^{m_1}} (z_2 - z_1) + e^{2\pi i(z_2 - z_1)}.
$$

Then $f$ is transcendental entire of order $\rho(f) = 1$, $\left(\frac{\partial}{\partial z_1} + \frac{\partial}{\partial z_2}\right) f \equiv \frac{1}{2} \ne 0$, $\Delta(f) \equiv 1 - \frac{1}{2^{m_1}} \ne 0$, and

$$
\left(\frac{\partial f}{\partial z_1} + \frac{\partial f}{\partial z_2}\right)^{m_1} + \Delta(f) = \frac{1}{2^{m_1}} + \left(1 - \frac{1}{2^{m_1}}\right) = 1.
$$

This refutes both the $m_1 \ge 3$ nonexistence claim and the $m_1 = 2$ classification.

---

## 3. Audit and Gap-Free Proof for Xu–Wang Open Problem 1.1 (Shift Equations)

Consider the actual shift equations of Open Problem 1.1 (line 301, Xu and Wang 2020) on $\mathbb{C}^n$ ($n \ge 2$):

$$
\left(\frac{\partial f(z)}{\partial z_1}\right)^{m_1} + f(z+c) = 1 \qquad \text{and} \qquad \left(\frac{\partial f(z)}{\partial z_1} + \frac{\partial f(z)}{\partial z_2}\right)^{m_1} + f(z+c) = 1.
$$

### 3.1 Omitted $\tau = 0$ Solution in Corollary 2.1 ($m_1 = 2$)

Corollary 2.1 (line 362) asserts that $\tau = \sum_{j=2}^n c_j \ne 0$ for all finite-order transcendental entire solutions of $(\partial_{z_1} f)^2 + f(z+c) = 1$. On $\mathbb{C}^3$ with $c = (0, \pi i, -\pi i) \ne 0$, we have $\tau = c_2 + c_3 = 0$, yet

$$
f(z_1, z_2, z_3) = 1 - \frac{1}{4} z_1^2 + z_1 e^{z_2 + z_3} - e^{2(z_2 + z_3)}
$$

is an order $1$ transcendental entire solution satisfying $(\partial_{z_1} f)^2 + f(z+c) = 1$.

### 3.2 Fatal Gap in `arXiv:2412.19338` and Complete Gap-Free Proof for $m_1 \ge 3$

At lines 563–565 and 631–633 of `main.tex`, the authors infer from $T(r, H) = S(r, f)$ that $H$ must be a polynomial $P(z)$, which is false whenever $H$ is a transcendental entire function of strictly smaller growth than $f$. Below is a complete, gap-free proof that neither shift equation has a finite-order transcendental entire solution when $m_1 \ge 3$.

**Theorem (Nonexistence for Xu–Wang Open Problem 1.1, $m_1 \ge 3$):**
Let $m_1 \ge 3$, $n \ge 2$, and $c \in \mathbb{C}^n$. Neither $\left(\frac{\partial f}{\partial z_1}\right)^{m_1} + f(z+c) = 1$ nor $\left(\frac{\partial f}{\partial z_1} + \frac{\partial f}{\partial z_2}\right)^{m_1} + f(z+c) = 1$ has a finite-order transcendental entire solution on $\mathbb{C}^n$.

**Proof:**
By the invertible linear change of variables $u_1 = z_1$, $u_2 = z_2 - z_1$, $u_j = z_j$ ($j \ge 3$), the operator $\frac{\partial}{\partial z_1} + \frac{\partial}{\partial z_2}$ transforms into $\frac{\partial}{\partial u_1}$ while preserving finite-order transcendental entire functions and shifts $z \mapsto z + c$. Thus it suffices to treat $D = \frac{\partial}{\partial z_1}$.

Suppose $f$ is a finite-order transcendental entire solution of $(Df)^{m_1} + f(z+c) = 1$ with $m_1 \ge 3$, and set $F := Df$. Differentiating with respect to $z_1$ gives

$$
m_1 F(z)^{m_1 - 1} DF(z) = -F(z+c).
$$

**Step 1 ($F$ is transcendental):**
If $F \equiv 0$, then $f(z+c) \equiv 1$, so $f$ is constant, a contradiction. Suppose $F$ is a non-zero polynomial, and let $d_1 = \deg_{z_1}(F) \ge 0$.
- If $d_1 = 0$, then $F(z) = p(z_2, \dots, z_n) \not\equiv 0$, so $f(z) = z_1 p(z_2, \dots, z_n) + h(z_2, \dots, z_n)$ for some entire $h$. Substituting into $F^{m_1} + f(z+c) = 1$ and differentiating with respect to $z_1$ gives $p(z_2 + c_2, \dots, z_n + c_n) \equiv 0$, contradicting $p \not\equiv 0$.
- If $d_1 \ge 1$, then $DF$ has $z_1$-degree $d_1 - 1$, so the left-hand side $m_1 F^{m_1-1} DF$ has $z_1$-degree $m_1 d_1 - 1$, whereas $-F(z+c)$ has $z_1$-degree $d_1$. Since $m_1 \ge 3$ and $d_1 \ge 1$, we have $m_1 d_1 - 1 > d_1$ (equivalently $(m_1 - 1) d_1 \ge 2 > 1$), a contradiction.

Hence $F$ is a finite-order transcendental entire function, and $DF \not\equiv 0$ (otherwise $F(z+c) \equiv 0$, contradicting $F \not\equiv 0$).

**Step 2 (Clunie-type estimate without assuming polynomiality):**
Set $P(z) := F(z)^{m_1 - 2} DF(z) = -\frac{1}{m_1} \frac{F(z+c)}{F(z)}$. Since $F$ is finite-order transcendental entire, the difference analogue of the logarithmic derivative lemma in $\mathbb{C}^n$ (Korhonen 2012, Cao–Korhonen 2016) yields

$$
T(r, P) = m(r, P) = m\left(r, -\frac{1}{m_1} \frac{F(z+c)}{F(z)}\right) = S(r, F).
$$

On $\partial B_n(r)$, split into $\{|F(z)| \ge 1\}$ and $\{|F(z)| < 1\}$. Since $m_1 - 2 \ge 1$:
- Where $|F(z)| \ge 1$: $|DF(z)| = |P(z)| / |F(z)|^{m_1 - 2} \le |P(z)|$, so $\log^+ |DF(z)| \le \log^+ |P(z)|$.
- Where $|F(z)| < 1$: $|DF(z)| = |F(z)| \cdot |DF(z)/F(z)| < |DF(z)/F(z)|$, so $\log^+ |DF(z)| \le \log^+ |DF(z)/F(z)|$.

Integrating over $\partial B_n(r)$ with respect to $\sigma_n$ and applying the logarithmic derivative lemma in $\mathbb{C}^n$ (Biancofiore–Stoll 1981) gives

$$
T(r, DF) = m(r, DF) \le m(r, P) + m\left(r, \frac{DF}{F}\right) = S(r, F).
$$

**Step 3 (Contradiction):**
Since $F^{m_1 - 2} = P / DF$ and $DF \not\equiv 0$, the first main theorem of Nevanlinna theory gives

$$
(m_1 - 2) T(r, F) = T(r, F^{m_1 - 2}) = T\left(r, \frac{P}{DF}\right) \le T(r, P) + T(r, DF) + O(1) = S(r, F).
$$

Because $m_1 - 2 \ge 1$, this implies $T(r, F) = S(r, F)$, contradicting that $F$ is transcendental. Q.E.D.

---

## 4. Lean 4 Formalization and Verification Summary

- **Formalization file:** `FermatPDDERefutation.lean` (930 lines, standalone pure `Init` Lean 4 `v4.36.0`, zero external imports, zero warnings).
- **Verification script:** `verify_all.py` (portable Python stdlib only; runs hygiene check, Lean 4 compilation + `#print axioms` audit, and independent complex-analytic numerical checks).

### Exported Lean 4 Theorems and Audited Dependencies

| Theorem | Mathematical Content | Dependencies |
|---|---|---|
| `DiffShiftRing.refute_theorem_2_1_all_exponents` | Refutes Theorem 2.1 for all distinct $(m_1, m_2)$ via $f = z_1 + E$ | `[propext]` |
| `DiffShiftRing.refute_theorem_2_1_both_transcendental` | Refutes Theorem 2.1 for $m_1 = 1 < 2k = m_2$ with both $G, \Delta(f)$ transcendental | `[propext, Quot.sound]` |
| `DiffShiftRing.refute_theorem_2_2_and_cor_2_1` | Refutes Theorem 2.2 and Corollary 2.1 for all $m_1 \ge 1$ (including $m_1 \ge 3$ and $m_1 = 2$) | `[propext]` |
| `DiffShiftRing.refute_theorem_2_3_and_cor_2_2` | Refutes Theorem 2.3 and Corollary 2.2 for all $m_1 \ge 1$ (including $m_1 \ge 3$ and $m_1 = 2$) | `[propext]` |
| `DiffShiftRing.theorem_2_2_line_572_algebraic_error` | Proves $1 - 2(-1/2) = 2 \ne 1$ (lines 572–574 error) | `[]` |
| `DiffShiftRing.cor_2_1_tau_zero_shift_solution` | Verifies $(\partial_{z_1} f)^2 + S(f) = 1$ with $c_1 = 0, \tau = 0$ | `[]` |
| `xu_wang_polynomial_degree_obstruction` | Proves $m_1 d_1 - 1 > d_1$ and $(m_1 - 1) d_1 \ne 1$ for $m_1 \ge 3, d_1 \ge 1$ | `[propext, Quot.sound]` |
| `dyadic_series_E_transcendental` | Concrete dyadic-series witness proving strict transcendence over polynomials | `[propext]` |

### Verified Command Outputs

- Lean 4 compilation: exited with code `0`, zero warnings, standard dependencies only.
- `python -B verify_all.py`: exited with code `0` (`ALL CHECKS PASSED.`).

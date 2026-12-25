# Resolution of Question 22 of Ballico–Gasparim–Rubilar (2022) (FORM-21832)

## 1. Problem Statement and Literature Audit (through December 2026)

- **Source paper**: E. Ballico, E. Gasparim, and F. Rubilar, *"25 open questions about vector bundles and their moduli"*, Proyecciones Journal of Mathematics **41**(2), 403–436 (April 2022) [arXiv:2106.06434]. Verbatim open-access PDF saved locally at `paper.pdf`.
- **Target question (Question 22, p. 423)**:
  > **Question 22.** "Is every admissible value of $h^1(W_1, \mathcal{E}nd(E))$ realized by some vector bundle $E$?"
- **Context (p. 422–423 of [BGR22] and [64] = E. Gasparim & T. Köppe, *"Sheaves on singular varieties"*, J. Singularities 2 (2010), 56–66, saved locally at `gasparim_koppe_2010.pdf`)**:
  - $W_1 := \mathrm{Tot}(\mathcal O_{\mathbb P^1}(-1) \oplus \mathcal O_{\mathbb P^1}(-1))$ is the resolved conifold (a smooth quasi-projective Calabi–Yau 3-fold covered by two affine charts $U_0 \cong \mathbb{A}^3_{(z,u,v)}$ and $U_\infty \cong \mathbb{A}^3_{(z^{-1}, zu, zv)}$ with overlap $U_{0\infty} = \mathrm{Spec}\, k[z, z^{-1}, u, v]$).
  - Every rank-2 algebraic vector bundle $E$ on $W_1$ with $c_1(E) = 0$ and splitting type $j \ge 0$ (meaning $E|_{\mathbb{P}^1} \cong \mathcal O_{\mathbb P^1}(-j) \oplus \mathcal O_{\mathbb P^1}(j)$) is given by an upper-triangular transition matrix on $U_{0\infty}$:

$$
T_p = \begin{pmatrix} z^j & p(z, u, v) \\ 0 & z^{-j} \end{pmatrix}, \qquad p \in \mathcal O(U_{0\infty}) \text{ with } p(z, 0, 0) = 0.
$$

  - Gasparim–Köppe [64, Theorem 5.3] defines the "admissible" interval of $h^1(W_1, \mathcal{E}nd(E))$ for splitting type $j$ as:

$$
\frac{j^3 + 3j^2 - j}{3} \le h^1(W_1, \mathcal End(E)) \le \frac{4j^3 - j}{3}.
$$

- **Literature audit through December 2026**:
  - Question 19 (already resolved by open PR #3684) was excluded as required.
  - Question 4 (Ulrich bundles on normal varieties) was resolved in late 2026 by A. F. Lopez (arXiv:2609.06678, Sep 2026) and O. Genç & A. F. Lopez (arXiv:2610.36231, Oct 2026).
  - **Question 22** has **zero prior proof or disproof** in the literature through December 2026 and zero overlapping open PR.

---

## 2. Main Results (Complete Negative Resolution + Bonus Refutation)

We give a **complete negative resolution** of Question 22 over **every field $k$** (in particular $k = \mathbb{C}$), together with an unexpected **refutation of the lower bound in Gasparim–Köppe [64, Theorem 5.3]** for $j = 3$:

### Theorem 1 — Exact Classification for Splitting Type $j = 2$ (`j2_exact_classification`, `j2_realized_values`)
For $j = 2$, the Gasparim–Köppe admissible interval is $[6, 10]$. Over any field $k$, every rank-2 vector bundle $E_p$ on $W_1$ with $c_1(E_p) = 0$ and splitting type $j = 2$ is upper-triangular gauge-equivalent to a canonical extension
$$p_{\mathrm{can}} = (a_0 + a_1 z) u + (b_0 + b_1 z) v + (c_1 u^2 + c_2 uv + c_3 v^2) z$$
with $a_0, a_1, b_0, b_1, c_1, c_2, c_3 \in k$, and its endomorphism cohomology dimension is **completely determined** by:

$$
h^1(W_1, \mathcal End(E_p)) = \begin{cases} 6 & \text{if } a_0 b_1 - a_1 b_0 \ne 0, \\ 7 & \text{if } a_0 b_1 - a_1 b_0 = 0 \text{ and } (a_0, a_1, b_0, b_1) \ne (0,0,0,0), \\ 9 & \text{if } (a_0, a_1, b_0, b_1) = (0,0,0,0) \text{ and } (c_1, c_2, c_3) \ne (0,0,0), \\ 10 & \text{if } p_{\mathrm{can}} = 0 \text{ (split bundle)}. \end{cases}
$$

In particular:
- All four values $\{6, 7, 9, 10\}$ are realized by explicit bundles.
- The admissible value **$8 \in [6, 10]$ is a GAP**: no rank-2 bundle of splitting type $j = 2$ achieves $h^1(W_1, \mathcal{E}nd(E)) = 8$ (`question22_negative_j2`).

### Theorem 2 — Global Impossibility of $h^1 = 8$ Across ALL Splitting Types $j \ge 0$ (`question22_negative_all_j`)
Over any field $k$, for **every** splitting type $j \ge 0$ and **every** rank-2 vector bundle $E_p$ on $W_1$ with $c_1(E_p) = 0$:
- $j = 0 \implies h^1(W_1, \mathcal{E}nd(E_p)) = 0$ (`j0_hasH1Dim_0`);
- $j = 1 \implies h^1(W_1, \mathcal{E}nd(E_p)) = 1$ (`j1_hasH1Dim_1`);
- $j = 2 \implies h^1(W_1, \mathcal{E}nd(E_p)) \in \{6, 7, 9, 10\}$ (`j2_exact_classification`);
- $j \ge 3 \implies h^1(W_1, \mathcal{E}nd(E_p)) \ge 12 > 8$ (`j_ge_3_h1_ge_12`, proved unconditionally from the $5$ degree $0$ and $8$ degree $1$ cocycles in $H^1(W_1, \mathcal{O}(-2j))$, whose coboundary image has dimension $\le 1$).

Therefore, **$h^1(W_1, \mathcal{E}nd(E_p)) = 8$ is NEVER realized by any rank-2 bundle with $c_1 = 0$ on $W_1$ of any splitting type $j \ge 0$**. Thus the answer to Question 22 is **NO**.

### Theorem 3 (Bonus) — Refutation of the Lower Bound in Gasparim–Köppe [64, Theorem 5.3] for $j = 3$ (`j3_refutes_GK_lower_bound`)
For $j = 3$, Gasparim–Köppe [64, Theorem 5.3] claims the lower bound
$$h^1(W_1, \mathcal{E}nd(E)) \ge \frac{3^3 + 3 \cdot 3^2 - 3}{3} = 17.$$
We exhibit the explicit 4-term extension polynomial
$$p_3(z, u, v) = (z^{-1} + z^2) u + (1 + z) v$$
and prove:
- **Formally in Lean 4 over EVERY field $k$** (arbitrary characteristic): via 20 explicit triangular $\mathbb{Z}$-unimodular Čech coboundary eliminations (combining both $c_{\mathrm{pos}} = B_{11} - B_{22}$ and the lower-left entry $B_{21}$),
  $$h^1(W_1, \mathcal{E}nd(E_{p_3})) \le 15 < 17.$$
- **Computationally over $\mathbb{Q}, \mathbb{F}_2, \mathbb{F}_3$** (`verify_all.py`): the full exact rank of the coboundary image inside the 35-dimensional canonical space $H^1(W_1, \mathcal{O}(-6))$ is $22$, giving the exact value
  $$h^1(W_1, \mathcal{E}nd(E_{p_3})) = 35 - 22 = 13 < 17.$$
- **Root cause of the error in [64, Theorem 5.3]**: Gasparim–Köppe's formula $(j^3 + 3j^2 - j)/3$ counts only the coboundaries coming from the upper-triangular subalgebra ($B_{21} = 0$, which for $p_3$ gives rank $17$ and $h^1 = 18$), omitting the nonlinear contribution of $B_{21} \in H^0(W_1, \mathcal{O}(2j))$ via $-p^2 B_{21} + z^{-j} p (B_{11} - B_{22})$. For $j = 1, 2$, the $B_{21}$-coboundaries happen to lie inside the $c_{\mathrm{pos}}$-image, so [64, Thm. 5.3] remains valid for $j = 1, 2$, but fails starting at $j = 3$.

---

## 3. Formal Verification Summary

### Lean 4 Formalization (`Question22Resolution.lean`)
- **Toolchain**: Lean 4 `v4.36.0`, `Init`-only (zero external imports, zero custom axioms, zero banned tokens anywhere in the file).
- **Size**: 5,628 lines, self-contained from field axioms through Laurent polynomial rings, $2 \times 2$ matrix algebra, Čech cohomology on $\{U_0, U_\infty\}$, upper-triangular gauge invariance, exact 3-step reduction to $H^1(W_1, \mathcal{O}(-2j))$, exact $j = 2$ classification, global $j \ge 0$ impossibility of $h^1 = 8$, and the $j = 3$ refutation of [64, Thm. 5.3].
- **Compilation**: Exit code `0`, zero errors, zero warnings.
- **Verified `#print axioms` output**:
  - `Question22.j2_exact_classification`: `[propext, Classical.choice, Quot.sound]`
  - `Question22.question22_negative_j2`: `[propext, Classical.choice, Quot.sound]`
  - `Question22.j2_realized_values`: `[propext, Classical.choice, Quot.sound]`
  - `Question22.question22_negative_all_j`: `[propext, Classical.choice, Quot.sound]`
  - `Question22.j3_refutes_GK_lower_bound`: `[propext, Classical.choice, Quot.sound]`

### Independent Python Verification (`verify_all.py`)
- **Dependencies**: Python 3 standard library only (`fractions`, `itertools`, `sys`).
- **Checks**:
  - Direct $2 \times 2$ matrix verification of all 4 realized values $\{6, 7, 9, 10\}$ for $j = 2$ over $\mathbb{Q}$ and $\mathbb{F}_2$.
  - Exhaustive verification over $\mathbb{F}_2$ ($2^7 = 128$ canonical bundles) and $\mathbb{F}_3$ ($3^7 = 2,187$ canonical bundles) confirming realized values $= \{6, 7, 9, 10\}$ and absence of $8$.
  - Direct $2 \times 2$ matrix verification for $j = 3$, $p_3 = (z^{-1} + z^2) u + (1 + z) v$, confirming $h^1 = 13 < 17$ over $\mathbb Q, \mathbb F_2, \mathbb F_3$, and $h^1 = 18$ when $B_{21} = 0$.
  - Verification of $j = 0 \Rightarrow h^1 = 0$ and $j = 1 \Rightarrow h^1 = 1$.
- **Result**: Exit code `0`, all assertions passed.

---

## 4. Files in Workspace

- `Question22Resolution.lean` — Complete pure Lean 4 (`v4.36.0`, `Init`-only) formal proof.
- `verify_all.py` — Independent stdlib-only Python 3 verification script.
- `REPORT.md` — This report.

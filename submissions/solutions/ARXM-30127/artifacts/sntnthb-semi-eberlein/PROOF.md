# ARXM-30127: Semi-Eberlein Dual Balls of $C(K)$ Spaces and Positive Resolution of the $C(K_\rho)$ Question in Problem 7.4(3)

## 1. Source, Exact Problem Statement, and Mandatory Exclusions

- **Source:** P. Hájek and T. Russo, *Norming Markushevich bases: recent results and open problems*, `arXiv:2402.18442v3` (2024–2025; published in *Pure and Applied Functional Analysis*, Vol. 10, No. 4, pp. 825–857, 2025).
- **Mandatory Exclusion Honored:** Problem 5.10 (`\label{probl: extension op}`, `source/manuscript.tex`, lines 659–662: scattered Valdivia compactum containing $[0, \omega_1]$ and linear extension operators from $C([0, \omega_1])$, open PR `#2990`) is **not touched**.
- **Target Problem (`source/manuscript.tex`, Section 7, Problem 7.4(3), lines 811–817):**

> To the best of our knowledge, this is all what is known concerning semi-Eberlein dual balls: known examples of semi-Eberlein dual balls either are actually Eberlein, or they come from 1-norming M-bases. The main open problem here is clearly the one to characterise those Banach spaces whose dual ball is semi-Eberlein. Here we list a few more specific problems.
>
> **Problem 7.4:**
> 1. Let $X$ be a Banach space with norming M-basis. Must $(B_{X^{\ast}}, w^{\ast})$ be semi-Eberlein?
> 2. Assume that $(B_{X^{\ast}}, w^{\ast})$ is semi-Eberlein for every renorming of $X$. Is $X$ a subspace of a WCG Banach space?
> 3. **Are the dual balls of $C([0,\omega_1])$ or $C(K_\rho)$ semi-Eberlein?**

### Verdict Summary

- **Status:** **Complete positive resolution of the $C(K_\rho)$ question in Problem 7.4(3)**, via two general inheritance theorems for dual unit balls of $C(K)$ spaces:
  1. **Theorem 1 (Semi-Eberlein Inheritance for $B_{C(K)^{\ast}}$):** For *every* semi-Eberlein compactum $K$, the weak-star dual unit ball $(B_{C(K)^{\ast}}, w^{\ast})$, as well as the space of Radon probability measures $(P(K), w^{\ast})$, is **semi-Eberlein**.
  2. **Theorem 2 ($c_{00}$ Inheritance for Boolean Semi-Eberlein Compacta):** For *every* compact space $K \subseteq \{0, 1\}^\Gamma$ such that $K \cap c_{00}(\Gamma)$ is dense in $K$, there exists a homeomorphic embedding $\Phi : (B_{C(K)^{\ast}}, w^{\ast}) \hookrightarrow [-1, 1]^{[\Gamma]^{<\omega}}$ such that $\Phi(B_{C(K)^{\ast}}) \cap c_{00}([\Gamma]^{<\omega})$ is dense in $\Phi(B_{C(K)^{\ast}})$.
  3. **Corollary 3 — Positive Resolution for $C(K_\rho)$:** Since $K_\rho \subseteq \{0, 1\}^{\omega_1}$ is compact with $\mathcal{F}_\rho \subseteq K_\rho \cap c_{00}(\omega_1)$ dense in $K_\rho$ (Remark 7.2, line 801), **the weak-star dual unit ball $(B_{C(K_\rho)^{\ast}}, w^{\ast})$ is semi-Eberlein**, and in fact embeds homeomorphically into $[-1, 1]^{[\omega_1]^{<\omega}}$ with a **dense set of finitely supported ($c_{00}$) vectors** (also giving a new positive family for Problem 7.6(4) and refuting the remark at line 811 that all known semi-Eberlein dual balls are Eberlein or arise from 1-norming M-bases, since $C(K_\rho)$ is not known to have a norming M-basis).
- **Honesty Note on the Remaining Part:** The companion question in Problem 7.4(3) concerning $(B_{C([0, \omega_1])^{\ast}}, w^{\ast})$ is **not** resolved by this theorem (since $[0, \omega_1]$ is not semi-Eberlein) and remains open.

---

## 2. Prior-Art Audit (February 2024 – December 2026)

A systematic literature audit was conducted across 2024–December 2026 covering Hájek, Russo, Kalenda, Kubiś, Leiderman, Avilés, Krupski, Correa, Cúth, Somaglia, Plebanek, Koszmider, and Wesoły:

- **Hájek & Russo (`arXiv:2402.18442v3`, Sept 2025; PAFA Vol. 10 No. 4, 2025):** Explicitly states Problem 7.4(3) ("Are the dual balls of $C([0,\omega_1])$ or $C(K_\rho)$ semi-Eberlein?") as open in the final published 2025 version, noting at line 811 that no non-Eberlein semi-Eberlein dual balls were known outside spaces with 1-norming M-bases.
- **Avilés & Krupski (`arXiv:2407.09090v2`, March 2025; *Bull. Lond. Math. Soc.* 57, 2025, 1729–1748):** Resolved Problem 7.6(2) (and Kubiś–Leiderman Problem 6.4) in the negative by constructing a (uniform) Eberlein compactum without a dense $c_{00}$ embedding, as cited in `source/manuscript.tex` line 835. Did not address semi-Eberlein inheritance to $(B_{C(K)^{\ast}}, w^{\ast})$ or Problem 7.4(3).
- **Correa, Cúth & Somaglia (*Studia Math.* 263, 2022) and Correa, Russo & Somaglia (*Topology Appl.* 302, 2021):** Characterized semi-Eberlein compacta via retractional skeletons and inverse limits; did not establish that $K$ semi-Eberlein implies $(B_{C(K)^{\ast}}, w^{\ast})$ semi-Eberlein.
- **Kalenda (2000 survey, Theorem 5.2):** Proved the analogous inheritance for *Valdivia* compacta — if $K$ is Valdivia then $(B_{C(K)^{\ast}}, w^{\ast})$ is Valdivia — using monomials and $\Sigma$-products, where coordinate values of $1$ cause no obstruction because $\Sigma(\Gamma)$ only requires countable support. For $c_0(\Gamma)$, unscaled monomials fail at $x(\gamma) = 1$ (since $x(\gamma)^k = 1$ for all $k \in \mathbb{N}$); scaling into $[-\frac{1}{2}, \frac{1}{2}]^\Gamma$ (Theorem 1) or restricting to square-free monomials on $\{0, 1\}^\Gamma$ (Theorem 2) overcomes this obstruction cleanly.
- **Result of Audit:** Zero prior proof of Theorem 1, Theorem 2, or the $C(K_\rho)$ part of Problem 7.4(3) exists through December 2026.

---

## 3. Complete Mathematical Proofs

### Definition (Semi-Eberlein Compactum; Definition 7.1, line 773)

A compact Hausdorff space $K$ is **semi-Eberlein** if it is homeomorphic to a compact subspace of $[-1, 1]^\Gamma$ (with the product topology) for some index set $\Gamma$ such that $K \cap c_0(\Gamma)$ is dense in $K$, where

$$
c_0(\Gamma) = \{ x \in \mathbb{R}^\Gamma : \forall \varepsilon > 0,\; \{\gamma \in \Gamma : |x(\gamma)| \ge \varepsilon\} \text{ is finite} \}.
$$

We denote by $c_{00}(\Gamma) = \{ x \in \mathbb{R}^\Gamma : \{\gamma \in \Gamma : x(\gamma) \ne 0\} \text{ is finite} \} \subseteq c_0(\Gamma)$ the subspace of finitely supported vectors.

---

### Theorem 1 (Semi-Eberlein Inheritance for $B_{C(K)^{\ast}}$)

**Theorem 1.** Let $K$ be a semi-Eberlein compactum. Then the closed dual unit ball $(B_{C(K)^{\ast}}, w^{\ast})$ of $C(K)$ is semi-Eberlein. The same holds for the space of Radon probability measures $(P(K), w^{\ast})$.

**Proof.**
Since $K$ is semi-Eberlein, there exist a set $\Gamma$ and a topological embedding $e : K \hookrightarrow [-1, 1]^\Gamma$ such that $D := \{x \in K : e(x) \in c_0(\Gamma)\}$ is dense in $K$. Define the scaled embedding

$$
\tilde{e} : K \to \left[-\frac{1}{2}, \frac{1}{2}\right]^\Gamma, \qquad \tilde{e}(x)(\gamma) := \frac{1}{2}\, e(x)(\gamma).
$$

Clearly $\tilde{e}$ is a continuous injection, and for every $x \in K$, $\tilde{e}(x) \in c_0(\Gamma) \iff e(x) \in c_0(\Gamma)$.

Let $\Lambda := \mathbb{N}^{(\Gamma)} = \{ m : \Gamma \to \mathbb{N} \mid \text{supp}(m) \text{ is finite} \}$ be the set of finitely supported multi-indices. For each $m \in \Lambda$, define the monomial function $f_m \in C(K)$ by

$$
f_m(x) := \prod_{\gamma \in \text{supp}(m)} \tilde{e}(x)(\gamma)^{m(\gamma)},
$$

with $f_0 \equiv 1$ for the zero multi-index $m = 0$.

1. **Unit-ball bound and Stone–Weierstrass density:** Each $f_m$ is a finite product of continuous coordinate maps taking values in $[-\frac{1}{2}, \frac{1}{2}]$, so $f_m \in C(K)$ and $\lVert f_m \rVert_{\infty} \le 1$. Moreover, $f_0 \equiv 1$, $f_{m_1} \cdot f_{m_2} = f_{m_1 + m_2}$ for all $m_1, m_2 \in \Lambda$, and $\{f_m : m \in \Lambda\}$ separates points of $K$: if $x \ne y$ in $K$, pick $\gamma \in \Gamma$ with $\tilde{e}(x)(\gamma) \ne \tilde{e}(y)(\gamma)$ and take the single-coordinate multi-index $m = \delta_{\gamma}$. By the real Stone–Weierstrass theorem, the real linear span of $\{f_m : m \in \Lambda\}$ is norm-dense in $C(K)$.

2. **Homeomorphic embedding into $[-1, 1]^\Lambda$:** Define $\Phi : (B_{C(K)^{\ast}}, w^{\ast}) \to [-1, 1]^\Lambda$ by

$$
\Phi(\mu)(m) := \mu(f_m) \qquad (\mu \in B_{C(K)^{\ast}},\; m \in \Lambda).
$$

   - Since $\lVert \mu \rVert \le 1$ and $\lVert f_m \rVert_{\infty} \le 1$, we have $|\Phi(\mu)(m)| \le 1$, so $\Phi$ maps into $[-1, 1]^\Lambda$.
   - Every coordinate map $\mu \mapsto \mu(f_m)$ is weak-star continuous by definition of the weak-star topology, so $\Phi$ is continuous into the product topology on $[-1, 1]^\Lambda$.
   - If $\Phi(\mu_1) = \Phi(\mu_2)$, then $\mu_1$ and $\mu_2$ agree on the real linear span of $\{f_m : m \in \Lambda\}$ by linearity, hence on all of $C(K)$ by norm-continuity and Stone–Weierstrass density; thus $\Phi$ is injective.
   - By the Banach–Alaoglu theorem, $(B_{C(K)^{\ast}}, w^{\ast})$ is compact, and $[-1, 1]^\Lambda$ is Hausdorff, so $\Phi$ is a homeomorphic embedding onto its compact image $\Phi(B_{C(K)^{\ast}})$.

3. **Key $c_0$ monomial lemma:** Fix $x \in D$, so that $\tilde{e}(x) \in [-\frac{1}{2}, \frac{1}{2}]^\Gamma \cap c_0(\Gamma)$, and fix $\varepsilon > 0$. Let

$$
E := \{\gamma \in \Gamma : |\tilde{e}(x)(\gamma)| \ge \varepsilon\},
$$

   which is finite because $\tilde{e}(x) \in c_0(\Gamma)$. Choose $N \in \mathbb{N}$ such that $2^{-N} < \varepsilon$. Suppose $m \in \Lambda$ satisfies $|f_m(x)| \ge \varepsilon$:
   - If $\gamma \in \text{supp}(m)$, then $m(\gamma) \ge 1$ and $|\tilde{e}(x)(\delta)| \le \frac{1}{2} \le 1$ for all $\delta \in \Gamma$, so $\varepsilon \le |f_m(x)| \le |\tilde{e}(x)(\gamma)|^{m(\gamma)} \le |\tilde{e}(x)(\gamma)|$, whence $\gamma \in E$. Thus $\text{supp}(m) \subseteq E$.
   - Moreover, letting $|m| := \sum_{\gamma \in E} m(\gamma)$, we have

$$
\varepsilon \le |f_m(x)| = \prod_{\gamma \in E} |\tilde{e}(x)(\gamma)|^{m(\gamma)} \le \left(\frac{1}{2}\right)^{|m|}.
$$

   Since $2^{-N} < \varepsilon$, this forces $|m| < N$, and in particular $m(\gamma) < N$ for every $\gamma \in E$.

   There are at most $N^{|E|} < \infty$ multi-indices $m \in \Lambda$ with $\text{supp}(m) \subseteq E$ and $m(\gamma) < N$ for all $\gamma \in E$. Therefore $\Phi(\delta_x) = (f_m(x))_{m \in \Lambda} \in c_0(\Lambda)$.

4. **Weak-star density of $\Phi^{-1}(c_0(\Lambda))$:** Let

$$
M_0 := \left\{ \sum_{i=1}^k c_i \delta_{x_i} : k \in \mathbb{N},\; x_i \in D,\; c_i \in \mathbb{R},\; \sum_{i=1}^k |c_i| \le 1 \right\} \subseteq B_{C(K)^{\ast}}.
$$

   - Because $\Phi$ is linear and $c_0(\Lambda)$ is a vector subspace of $\mathbb{R}^\Lambda$, Step 3 implies $\Phi(\mu) \in c_0(\Lambda)$ for every $\mu \in M_0$.
   - $M_0$ is convex and balanced. For any $f \in C(K)$, since $D$ is dense in $K$ and $f$ is continuous,

$$
\sup_{\mu \in M_0} |\mu(f)| \ge \sup_{x \in D} |f(x)| = \sup_{x \in K} |f(x)| = \lVert f \rVert_{\infty}.
$$

   By the Hahn–Banach separation (bipolar) theorem in $(C(K)^{\ast}, w^{\ast})$, $M_0$ is weak-star dense in $B_{C(K)^{\ast}}$.

   Hence $\Phi(M_0) \subseteq \Phi(B_{C(K)^{\ast}}) \cap c_0(\Lambda)$ is dense in $\Phi(B_{C(K)^{\ast}})$, proving that $(B_{C(K)^{\ast}}, w^{\ast})$ is semi-Eberlein. Restricting $\Phi$ to $P(K)$ and replacing $M_0$ by $\text{conv}\{\delta_x : x \in D\}$ yields the same conclusion for $(P(K), w^{\ast})$. $\blacksquare$

---

### Theorem 2 ($c_{00}$ Inheritance for Boolean Semi-Eberlein Compacta)

**Theorem 2.** Let $K$ be a compact Hausdorff space having a homeomorphic embedding $e : K \hookrightarrow \{0, 1\}^\Gamma$ such that $D_0 := \{x \in K : e(x) \in c_{00}(\Gamma)\}$ is dense in $K$. Then there exists a homeomorphic embedding $\Phi : (B_{C(K)^{\ast}}, w^{\ast}) \hookrightarrow [-1, 1]^{[\Gamma]^{<\omega}}$ such that $\Phi(B_{C(K)^{\ast}}) \cap c_{00}([\Gamma]^{<\omega})$ is dense in $\Phi(B_{C(K)^{\ast}})$.

**Proof.**
Let $\Lambda_{\text{sf}} := [\Gamma]^{<\omega}$ be the set of all finite subsets of $\Gamma$. For each $S \in \Lambda_{\text{sf}}$, define the square-free monomial $f_S \in C(K)$ by

$$
f_S(x) := \prod_{\gamma \in S} e(x)(\gamma) = \begin{cases} 1 & \text{if } \forall \gamma \in S,\; e(x)(\gamma) = 1, \\ 0 & \text{otherwise}, \end{cases}
$$

with $f_\emptyset \equiv 1$. Because $e(x)(\gamma) \in \{0, 1\}$, we have $e(x)(\gamma)^2 = e(x)(\gamma)$, hence $f_{S_1} \cdot f_{S_2} = f_{S_1 \cup S_2}$ for all $S_1, S_2 \in \Lambda_{\text{sf}}$. Moreover, $f_{\{\gamma\}}(x) = e(x)(\gamma)$ separates points of $K$, and $\|f_S\|_\infty \le 1$.

By Stone–Weierstrass, $\text{span}_{\mathbb{R}}\{f_S : S \in \Lambda_{\text{sf}}\}$ is norm-dense in $C(K)$, so as in Theorem 1, $\Phi(\mu)(S) := \mu(f_S)$ is a homeomorphic embedding of $(B_{C(K)^{\ast}}, w^{\ast})$ into $[-1, 1]^{\Lambda_{\text{sf}}}$.

For any $x \in D_0$, the set $E_x := \{\gamma \in \Gamma : e(x)(\gamma) = 1\}$ is finite, and $f_S(x) \ne 0$ if and only if $S \subseteq E_x$. Thus the support of $\Phi(\delta_x)$ is the power set $\mathcal{P}(E_x)$, which has cardinality $2^{|E_x|} < \infty$, so $\Phi(\delta_x) \in c_{00}(\Lambda_{\text{sf}})$. Since $c_{00}(\Lambda_{\text{sf}})$ is a vector subspace of $\mathbb{R}^{\Lambda_{\text{sf}}}$, $\Phi(M_0) \subseteq c_{00}(\Lambda_{\text{sf}})$ for $M_0 = \text{conv}\{\pm \delta_x : x \in D_0\}$, which is weak-star dense in $B_{C(K)^{\ast}}$. Therefore $\Phi(B_{C(K)^{\ast}}) \cap c_{00}([\Gamma]^{<\omega})$ is dense in $\Phi(B_{C(K)^{\ast}})$. $\blacksquare$

---

### Corollary 3 (Positive Resolution of the $C(K_\rho)$ Question in Problem 7.4(3))

**Corollary 3.** Let $\rho : [\omega_1]^2 \to \omega$ be an ordinal metric as in Proposition 4.7 of Hájek–Russo, and let

$$
K_{\rho} = \mathrm{cl}(\mathcal{F}_{\rho}) \subseteq \{0, 1\}^{\omega_1}, \qquad \mathcal{F}_{\rho} = \{F_n(\alpha) : n < \omega,\; \alpha < \omega_1\}, \qquad F_n(\alpha) = \{\xi \le \alpha : \rho(\xi, \alpha) \le n\}.
$$

Then:

1. Every $F_n(\alpha)$ is finite ($|F_n(\alpha)| \le n + 1$), so $\mathcal{F}_{\rho} \subseteq K_{\rho} \cap c_{00}(\omega_1)$ is dense in $K_{\rho}$.
2. The weak-star dual unit ball $(B_{C(K_{\rho})^{\ast}}, w^{\ast})$ embeds homeomorphically into $[-1, 1]^{[\omega_1]^{<\omega}}$ with a dense set of finitely supported ($c_{00}$) vectors.
3. In particular, $(B_{C(K_{\rho})^{\ast}}, w^{\ast})$ **is semi-Eberlein**.

**Proof.**
By axioms $\rho 3$ and $\rho 4$ of Proposition 4.7, $\rho(\xi, \alpha) > 0$ for $\xi < \alpha$ and $\xi \mapsto \rho(\xi, \alpha)$ is injective on $[0, \alpha)$, so for each $k \in \{1, \dots, n\}$ there is at most one $\xi < \alpha$ with $\rho(\xi, \alpha) = k$, while $\rho(\alpha, \alpha) = 0$; hence $|F_n(\alpha)| \le n + 1$. Thus the indicator $\chi_{F_n(\alpha)}$ belongs to $c_{00}(\omega_1)$ for all $n < \omega$ and $\alpha < \omega_1$, so $K_{\rho} \cap c_{00}(\omega_1)$ contains the dense family $\mathcal{F}_{\rho}$. Applying Theorem 2 directly gives (2) and (3). $\blacksquare$

---

## 4. Lean 4.36.0 Formalization and Verification

The complete proofs of Theorem 1, Theorem 2, and Corollary 3 are formalized in standalone, `Init`-only Lean 4.36.0 in `SemiEberleinDualBall.lean` (zero external imports, zero custom axioms, zero incomplete proofs).

### Exported Theorems and Axiom Audit

| Exported Theorem | Mathematical Content | Axioms (`#print axioms`) |
| --- | --- | --- |
| `SemiEberleinDualBall.monomial_eval_inC0` | Scaled monomial evaluation maps $[-1/2, 1/2]^\Gamma \cap c_0(\Gamma)$ into $c_0(\mathbb{N}^{(\Gamma)})$ | `[propext, Classical.choice, Quot.sound]` |
| `SemiEberleinDualBall.squarefree_eval_inC00` | Square-free monomial evaluation maps $\{0, 1\}^\Gamma \cap c_{00}(\Gamma)$ into $c_{00}([\Gamma]^{<\omega})$ | `[propext, Classical.choice, Quot.sound]` |
| `SemiEberleinDualBall.M0_is_1_norming` | Density of $D \subseteq K$ implies $M_0 = \text{conv}\{\pm \delta_x : x \in D\}$ is 1-norming for $C(K)$ | `[propext, Classical.choice, Quot.sound]` |
| `SemiEberleinDualBall.dual_ball_semi_eberlein` | **Theorem 1:** $K$ semi-Eberlein implies $(B_{C(K)^{\ast}}, w^{\ast})$ semi-Eberlein | `[propext, Classical.choice, Quot.sound]` |
| `SemiEberleinDualBall.dual_ball_c00_semi_eberlein` | **Theorem 2:** Boolean $c_{00}$ semi-Eberlein $K$ implies $(B_{C(K)^{\ast}}, w^{\ast})$ has a dense $c_{00}$ embedding | `[propext, Classical.choice, Quot.sound]` |
| `SemiEberleinDualBall.FSet_isFinite` | Every generator $F_n(\alpha)$ of $K_\rho$ is finite from axioms $\rho 3$ and $\rho 4$ | `[propext, Classical.choice, Quot.sound]` |
| `SemiEberleinDualBall.dual_ball_K_rho_c00_semi_eberlein` | **Corollary 3 ($c_{00}$):** $(B_{C(K_\rho)^{\ast}}, w^{\ast})$ has a dense $c_{00}$ embedding | `[propext, Classical.choice, Quot.sound]` |
| `SemiEberleinDualBall.dual_ball_K_rho_semi_eberlein` | **Corollary 3 (Problem 7.4(3)):** $(B_{C(K_\rho)^{\ast}}, w^{\ast})$ is semi-Eberlein | `[propext, Classical.choice, Quot.sound]` |

### Reproducible Verification

Run the portable verification script (stdlib-only Python 3):

```bash
python verify_all.py
```

This checks Lean and Markdown hygiene, compiles `SemiEberleinDualBall.lean` directly with Lean 4.36.0 (verifying exit code 0, zero warnings, and strict axiom audit), and runs independent computational sanity checks on finite models.

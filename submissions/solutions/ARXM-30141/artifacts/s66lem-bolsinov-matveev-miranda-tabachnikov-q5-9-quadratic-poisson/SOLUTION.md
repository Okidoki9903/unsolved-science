# [ARXM-30141] Solution: Unconditional Negative Resolution of Question 5.9 (Quadratic Poisson Integrability in All Dimensions n >= 3)

## 1. Target Identification & Verbatim Primary Source Statement

- **Catalog ID:** `ARXM-30141` (`unsolvedscience.org`, `formal-sciences.json`)
- **Primary Source:** Alexey Bolsinov, Vladimir S. Matveev, Eva Miranda, and Serge Tabachnikov, *Open Problems, Questions, and Challenges in Finite-Dimensional Integrable Systems*, **Philosophical Transactions of the Royal Society A** **376** (2018), 20170424; arXiv: [`1804.03737v2`](https://arxiv.org/abs/1804.03737) (local TeX downloaded to `<primary-source-archive>`).
- **Exact Location:** Section 5 (*Bi-Hamiltonian integrable systems*), Subsection 5.2 (*Argument shift method and Jordan-Kronecker invariants of Lie algebras*), lines 1156–1161 of `main.tex` (with the definition of integrability on Poisson manifolds given in Section 5, lines 980–986).

### Verbatim Statement (extracted from `<primary-source-archive>`)

Lines 980–986 (definition of integrability for a Poisson bracket):
> In local coordinates, a Poisson bracket can be written as
> $$\{f, g\}(x) = \sum_{i,j}^n A^{ij}(x) \frac{\partial f}{\partial x_i} \frac{\partial g}{\partial x_j},$$
> where $A = \bigl(A^{ij}(x)\bigr)$ is the corresponding Poisson tensor. If the rank of $A$ is smaller than the dimension of $M$, the basic definition of a finite-dimensional integrable systems given in Introduction needs a small modification. Namely, we will assume that the number of independent commuting first integrals (including the Hamiltonian $H$) equals
> $$\frac{1}{2}(\dim M + \operatorname{corank} A)$$
> where the corank of $A$ is taken at a generic point.

Lines 1156–1161 (**Question 5.9**):
> It is a very general question whether or not a given symplectic (Poisson) manifold $M$ admits an integrable system with good properties. In particular, if $M$ is a vector space endowed with a polynomial Poisson bracket, we are interested in integrable systems defined on $M$ by a collection of Poisson commuting polynomials. For a linear Poisson bracket (5.2), such a polynomial integrable system always exists. This statement, known as Mischenko-Fomenko conjecture, was proved by S. Sadetov [148] in 2004. What can we say about polynomial Poisson brackets of higher degrees?
>
> **Question 5.9.** *Is it true that for any quadratic Poisson bracket (defined on a vector space), there exists a polynomial integrable system?*

---

## 2. Verdict & Summary of Main Results

**ANSWER: NO (Unconditionally Disproved in Every Dimension $n \ge 3$, Including Generically Symplectic Brackets and Explicit Integer-Coefficient Brackets).**

In stark contrast to Sadetov's theorem (2004) for linear (Lie–Poisson) brackets:

1. **Theorem 1 (Optimal Obstruction in Every Dimension $n \ge 3$):** For every integer $n \ge 3$ and every skew-symmetric matrix $C = (c_{ij})_{1 \le i,j \le n} \in M_n(\mathbb{R})$ whose $\binom{n}{2}$ strictly upper-triangular entries $\{c_{ij} : 1 \le i < j \le n\}$ are $\mathbb{Q}$-linearly independent, the homogeneous quadratic (log-canonical) Poisson bracket
   $$\{x_i, x_j\} = c_{ij} x_i x_j \qquad (1 \le i, j \le n)$$
   on $\mathbb{R}^n$ (and $\mathbb{C}^n$) admits **no pair of algebraically independent Poisson-commuting polynomials** $f, g \in \mathbb{C}[x_1, \dots, x_n]$. That is, the maximal transcendence degree of a Poisson-commutative subalgebra of $\mathbb{C}[x_1, \dots, x_n]$ is **$1$**, whereas integrability requires $\frac{1}{2}(n + \operatorname{corank} A) \ge \lceil n/2 \rceil \ge 2$. When $n = 2m \ge 4$ and $\det C \neq 0$, the bracket is **generically symplectic** ($\operatorname{corank} A = 0$, zero Casimirs).

2. **Theorem 2 (No Rational or Algebraic Integrable System in $n = 3$):** For $n = 3$ and any $C = (c_{ij})$ with $\mathbb{Q}$-linearly independent $(c_{12}, c_{13}, c_{23})$, **no two algebraically independent algebraic functions** $f, g \in \overline{\mathbb{C}(x_1, x_2, x_3)}$ satisfy $\{f, g\} = 0$. (In particular, neither a polynomial, rational, nor algebraic integrable system exists.)

3. **Theorem 3 (Explicit $\mathbb{Z}$-Coefficient Quadratic Poisson Brackets via Galois Descent):** The failure is not an artifact of irrational real coefficients.
   - **Theorem 3a ($n = 3$, rank $2$, corank $1$):** Via cyclic cubic Galois descent from $P_3(t) = t^3 + t^2 - 2t - 1$, the explicit homogeneous quadratic Poisson bracket with **integer coefficients** on $\mathbb{R}^3$,
     $$\{x_1, x_2\} = -3 x_1^2 - 5 x_1 x_2 - 3 x_1 x_3 + 2 x_2^2 + x_2 x_3 + x_3^2,$$
     $$\{x_1, x_3\} = -2 x_1^2 - x_1 x_2 - 2 x_1 x_3 - x_2^2 + 3 x_2 x_3 + 3 x_3^2,$$
     $$\{x_2, x_3\} = x_1^2 - 3 x_1 x_2 + 8 x_1 x_3 - 3 x_2^2 + 2 x_2 x_3 + 9 x_3^2,$$
     admits no pair of algebraically independent commuting polynomials, rational functions, or algebraic functions over $\mathbb{C}$.
   - **Theorem 3b ($n = 4$, generically symplectic, rank $4$, corank $0$):** Let $T \in M_4(\mathbb{Z})$ be the companion matrix of the totally real $S_4$-quartic $P_4(t) = t^4 - 4t^2 - t + 1$. The companion-wedge quadratic Poisson tensor
     $$A^{(4)}(x) := (T x) x^\top - x (T x)^\top + (T^2 x)(T^3 x)^\top - (T^3 x)(T^2 x)^\top \in M_4(\mathbb{Z}[x_1, x_2, x_3, x_4])$$
     is a homogeneous quadratic Poisson bracket with **exact integer coefficients**, is **generically symplectic** with $\det A^{(4)}(x) = N(x)^2$ (where $N(x) = \det(x_1 I + x_2 T + x_3 T^2 + x_4 T^3)$ is the norm form, so $\det A^{(4)}(1,0,0,0) = 1$), and admits **no pair of algebraically independent Poisson-commuting polynomials** over $\mathbb{C}$.

*(Note: In $n = 1$ or $n = 2$, $\frac{1}{2}(n + \operatorname{corank} A) = 1$, so any single coordinate $f = x_1$ trivially forms a polynomial integrable system. Thus $n = 3$ is the exact minimal dimension for a counterexample, and $n = 4$ is the exact minimal dimension for a generically symplectic counterexample.)*

---

## 4. Complete Self-Contained Rigorous Proofs

### 4.1 Preliminaries on Log-Canonical Quadratic Poisson Brackets

Let $n \ge 3$ and let $C = (c_{ij})_{1 \le i,j \le n} \in M_n(\mathbb{C})$ be any skew-symmetric matrix ($c_{ij} = -c_{ji}$). Define the bilinear skew-symmetric bracket on $\mathbb{C}[x_1, \dots, x_n]$ by
$$\{f, g\} := \sum_{i,j=1}^n c_{ij} x_i x_j \frac{\partial f}{\partial x_i} \frac{\partial g}{\partial x_j}. \tag{1}$$

**Lemma 4.1 (Poisson Structure & Monomial Formula).**
1. The bracket (1) satisfies the Leibniz rule and the Jacobi identity identically on $\mathbb{C}[x_1, \dots, x_n]$ (and restricts to a real homogeneous quadratic Poisson bracket on $\mathbb{R}^n$ whenever $C \in M_n(\mathbb{R})$).
2. For any multi-indices $\alpha, \beta \in \mathbb{Z}_{\ge 0}^n$, writing $x^\alpha := x_1^{\alpha_1} \cdots x_n^{\alpha_n}$,
   $$\{x^\alpha, x^\beta\} = (\alpha^\top C \beta)\, x^{\alpha + \beta}. \tag{2}$$
3. At any point $x \in (\mathbb{C}^*)^n$, the Poisson matrix is $A(x) = \operatorname{diag}(x_1, \dots, x_n)\, C \, \operatorname{diag}(x_1, \dots, x_n)$, so $\operatorname{rank} A(x) = \operatorname{rank} C$ and the generic corank is $\operatorname{corank} A = n - \operatorname{rank} C$.

*Proof.*
(2) Since $x_i \frac{\partial x^\alpha}{\partial x_i} = \alpha_i x^\alpha$ holds identically for every $\alpha_i \in \mathbb{Z}_{\ge 0}$ (including $\alpha_i = 0$), substituting into (1) gives $\{x^\alpha, x^\beta\} = \sum_{i,j} c_{ij} \alpha_i \beta_j x^{\alpha + \beta} = (\alpha^\top C \beta) x^{\alpha + \beta}$.
(1) Bilinearity, skew-symmetry, and the Leibniz rule are immediate from (1) and $C^\top = -C$. For the Jacobi identity, by trilinearity it suffices to check monomials $x^\alpha, x^\beta, x^\gamma$:
$$\{x^\alpha, \{x^\beta, x^\gamma\}\} = (\beta^\top C \gamma)\,(\alpha^\top C (\beta + \gamma))\, x^{\alpha + \beta + \gamma}.$$
Summing cyclically over $(\alpha, \beta, \gamma)$ and using $u^\top C v = -v^\top C u$, the six pairwise products in
$$(\beta^\top C \gamma)(\alpha^\top C \beta + \alpha^\top C \gamma) + (\gamma^\top C \alpha)(\beta^\top C \gamma + \beta^\top C \alpha) + (\alpha^\top C \beta)(\gamma^\top C \alpha + \gamma^\top C \beta)$$
cancel in three opposite pairs:
- $(\beta^\top C \gamma)(\alpha^\top C \beta) + (\alpha^\top C \beta)(\gamma^\top C \beta) = (\alpha^\top C \beta)(\beta^\top C \gamma + \gamma^\top C \beta) = 0$,
- $(\beta^\top C \gamma)(\alpha^\top C \gamma) + (\gamma^\top C \alpha)(\beta^\top C \gamma) = (\beta^\top C \gamma)(\alpha^\top C \gamma + \gamma^\top C \alpha) = 0$,
- $(\gamma^\top C \alpha)(\beta^\top C \alpha) + (\alpha^\top C \beta)(\gamma^\top C \alpha) = (\gamma^\top C \alpha)(\beta^\top C \alpha + \alpha^\top C \beta) = 0$.
(3) Immediate because $\operatorname{diag}(x_1, \dots, x_n)$ is invertible on the Zariski-open set $(\mathbb{C}^*)^n$. $\square$

---

### 4.2 Proof of Theorem 1 (All Dimensions $n \ge 3$)

**Theorem 1.** *Let $n \ge 3$ and let $C = (c_{ij})_{1 \le i,j \le n} \in M_n(\mathbb{C})$ be a skew-symmetric matrix such that the $\binom{n}{2}$ numbers $\{c_{ij} : 1 \le i < j \le n\}$ are linearly independent over $\mathbb{Q}$. If $f, g \in \mathbb{C}[x_1, \dots, x_n]$ satisfy $\{f, g\} = 0$ with respect to (1), then $f$ and $g$ are algebraically dependent over $\mathbb{C}$. Consequently, the bracket (1) admits no polynomial integrable system on $\mathbb{R}^n$ or $\mathbb{C}^n$.*

*Proof.*
For any polynomial $h = \sum_{\alpha \in \mathbb{Z}_{\ge 0}^n} h_\alpha x^\alpha \in \mathbb{C}[x_1, \dots, x_n]$, write $[x^\alpha] h := h_\alpha$ and $S_h := \{\alpha \in \mathbb{Z}_{\ge 0}^n : h_\alpha \neq 0\}$.

**Step 1 (Reduction to zero constant term).**
Replacing $f, g$ by $f - f(0)$ and $g - g(0)$ preserves both $\{f, g\} = 0$ and algebraic (in)dependence over $\mathbb{C}$. If either resulting polynomial is $0$, then $f, g$ are algebraically dependent. Henceforth assume $f, g \neq 0$ with $f(0) = g(0) = 0$, so $S_f$ and $S_g$ are nonempty finite subsets of $\mathbb{Z}_{\ge 0}^n \setminus \{0\}$.

**Step 2 (Extremal monomial orthogonality).**
Let $p, q \in \mathbb{C}[x_1, \dots, x_n] \setminus \{0\}$ satisfy $p(0) = q(0) = 0$ and $\{p, q\} = 0$. Suppose a linear functional $\ell \in \mathbb{R}^n$ (acting via $\ell \cdot \alpha = \sum_{i=1}^n \ell_i \alpha_i$) attains its unique maximum on $S_p$ at $\alpha_0 \in S_p$ and its unique maximum on $S_q$ at $\beta_0 \in S_q$.
For every pair $(\alpha, \beta) \in S_p \times S_q \setminus \{(\alpha_0, \beta_0)\}$, we have $\ell \cdot \alpha \le \ell \cdot \alpha_0$ and $\ell \cdot \beta \le \ell \cdot \beta_0$ with at least one strict inequality, whence $\ell \cdot (\alpha + \beta) < \ell \cdot (\alpha_0 + \beta_0)$, so $\alpha + \beta \neq \alpha_0 + \beta_0$.
By (2),
$$0 = [x^{\alpha_0 + \beta_0}]\{p, q\} = ([x^{\alpha_0}] p)\,([x^{\beta_0}] q)\,(\alpha_0^\top C \beta_0).$$
Since $[x^{\alpha_0}] p \neq 0$ and $[x^{\beta_0}] q \neq 0$, we conclude that $\alpha_0^\top C \beta_0 = 0$.

**Step 3 (Collinearity of extremal lattice vectors).**
For any $\alpha, \beta \in \mathbb{Z}_{\ge 0}^n \setminus \{0\}$ satisfying $\alpha^\top C \beta = 0$, skew-symmetry of $C$ gives
$$0 = \alpha^\top C \beta = \sum_{1 \le i < j \le n} c_{ij} (\alpha_i \beta_j - \alpha_j \beta_i).$$
Because every minor $\alpha_i \beta_j - \alpha_j \beta_i$ is an integer and $\{c_{ij} : 1 \le i < j \le n\}$ are $\mathbb{Q}$-linearly independent, we obtain
$$\alpha_i \beta_j - \alpha_j \beta_i = 0 \qquad \text{for all } 1 \le i < j \le n.$$
Set $d_\alpha := \gcd(\alpha_1, \dots, \alpha_n) \in \mathbb{Z}_{>0}$ and let $v := \alpha / d_\alpha \in \mathbb{Z}_{\ge 0}^n \setminus \{0\}$, so $\gcd(v_1, \dots, v_n) = 1$. Fix $i_0$ with $v_{i_0} > 0$. For all $j$, $v_{i_0} \beta_j = \beta_{i_0} v_j$. Choosing integers $r_1, \dots, r_n$ with $\sum_{j=1}^n r_j v_j = 1$ gives $\frac{\beta_{i_0}}{v_{i_0}} = \sum_{j=1}^n r_j \beta_j \in \mathbb{Z}$. Since $\beta \in \mathbb{Z}_{\ge 0}^n \setminus \{0\}$, $d_\beta := \beta_{i_0} / v_{i_0} \in \mathbb{Z}_{>0}$, and therefore
$$\alpha = d_\alpha v, \qquad \beta = d_\beta v \qquad (d_\alpha, d_\beta \in \mathbb{Z}_{>0}).$$

**Step 4 (Fixing a positive generic functional and open stability neighborhood).**
For any finite nonempty set $S \subset \mathbb{Z}_{\ge 0}^n$, define the finite hyperplane union
$$B(S) := \bigcup_{\substack{\alpha, \alpha' \in S \\ \alpha \neq \alpha'}} \{\ell \in \mathbb{R}^n : \ell \cdot (\alpha - \alpha') = 0\}.$$
Since $\mathbb{R}_{>0}^n$ is nonempty and open, the complement $\mathbb{R}_{>0}^n \setminus (B(S_f) \cup B(S_g))$ is nonempty and open. Choose $\ell_0 \in \mathbb{R}_{>0}^n \setminus (B(S_f) \cup B(S_g))$. Then $\ell_0$ attains its unique maximum on $S_f$ at some $\alpha_0 \in S_f$ and its unique maximum on $S_g$ at some $\beta_0 \in S_g$. By Steps 2 and 3, there exist a unique primitive vector $v \in \mathbb{Z}_{\ge 0}^n \setminus \{0\}$ (with $\gcd(v_1, \dots, v_n) = 1$) and integers $m_f, m_g \in \mathbb{Z}_{>0}$ such that
$$\alpha_0 = m_f v, \qquad \beta_0 = m_g v.$$
Because $S_f$ is finite and $\ell_0 \cdot \alpha_0 > \ell_0 \cdot \alpha$ for all $\alpha \in S_f \setminus \{\alpha_0\}$, there exists a nonempty open neighborhood $U \subset \mathbb{R}_{>0}^n$ of $\ell_0$ such that every $\ell \in U$ attains its unique maximum on $S_f$ at the same vector $\alpha_0 = m_f v$.

**Step 5 (Injective coefficient extraction on $W_N$).**
For each integer $N \ge 1$, define the $\mathbb{C}$-vector subspace of $\mathbb{C}[f, g] \subset \mathbb{C}[x_1, \dots, x_n]$:
$$W_N := \operatorname{span}_{\mathbb{C}}\bigl\{f^a g^b : a, b \in \mathbb{Z}_{\ge 0},\; a m_f + b m_g \le N\bigr\},$$
and the $\mathbb{C}$-linear map
$$\Psi_N : W_N \to \mathbb{C}^{N+1}, \qquad \Psi_N(h) := \bigl([x^0] h,\; [x^v] h,\; [x^{2v}] h,\; \dots,\; [x^{Nv}] h\bigr).$$
We claim that $\Psi_N$ is **injective**. Suppose $h \in W_N$ satisfies $\Psi_N(h) = 0$, and assume for contradiction that $h \neq 0$.
1. Since $[x^0] h = 0$ and $h \neq 0$, we have $h(0) = 0$ and $S_h \subset \mathbb{Z}_{\ge 0}^n \setminus \{0\}$ is nonempty.
2. Since $\{f, g\} = 0$ and $\{f, f\} = 0$, the Leibniz rule gives $\{f, f^a g^b\} = 0$ for all $a, b \ge 0$, so by linearity $\{f, h\} = 0$.
3. Every $\gamma \in S_{f^a g^b}$ is a sum of $a$ vectors from $S_f$ and $b$ vectors from $S_g$, hence
   $$\ell_0 \cdot \gamma \le a(\ell_0 \cdot \alpha_0) + b(\ell_0 \cdot \beta_0) = (a m_f + b m_g)(\ell_0 \cdot v) \le N (\ell_0 \cdot v).$$
   Since $S_h \subset \bigcup_{a m_f + b m_g \le N} S_{f^a g^b}$, every $\gamma \in S_h$ satisfies $\ell_0 \cdot \gamma \le N (\ell_0 \cdot v)$.
4. Because $U$ is nonempty open and $B(S_h)$ is a finite union of proper hyperplanes, choose $\tilde{\ell} \in U \setminus B(S_h)$. Then $\tilde{\ell}$ attains its unique maximum on $S_f$ at $\alpha_0 = m_f v$ (as $\tilde{\ell} \in U$) and its unique maximum on $S_h$ at some $\gamma_0 \in S_h$ (as $\tilde{\ell} \notin B(S_h)$).
5. Applying Steps 2 and 3 to $(f, h)$ and $\tilde{\ell}$ yields $\gamma_0^\top C \alpha_0 = 0$, hence $\gamma_0 = m v$ for some integer $m \ge 1$ (since $v$ is primitive and $\gamma_0 \in \mathbb{Z}_{\ge 0}^n \setminus \{0\}$).
6. Since $\gamma_0 = m v \in S_h$, item 3 gives $m (\ell_0 \cdot v) = \ell_0 \cdot \gamma_0 \le N (\ell_0 \cdot v)$. As $\ell_0 \in \mathbb{R}_{>0}^n$ and $v \in \mathbb{Z}_{\ge 0}^n \setminus \{0\}$, we have $\ell_0 \cdot v > 0$, so $1 \le m \le N$.
7. Thus $[x^{mv}] h \neq 0$ for some $m \in \{1, \dots, N\}$, contradicting $\Psi_N(h) = 0$.

Hence $\Psi_N$ is injective, which implies $\dim_{\mathbb{C}} W_N \le N + 1$ for every $N \ge 1$.

**Step 6 (Dimension contradiction).**
Suppose for contradiction that $f$ and $g$ are algebraically independent over $\mathbb{C}$. Then the monomials $\{f^a g^b : a, b \in \mathbb{Z}_{\ge 0}\}$ are $\mathbb{C}$-linearly independent. Set $M := \max(m_f, m_g) \ge 1$ and $N := 3 M^2$. Every pair $(a, b) \in \mathbb{Z}_{\ge 0}^2$ with $a + b \le 3 M$ satisfies $a m_f + b m_g \le M(a + b) \le 3 M^2 = N$, so
$$\dim_{\mathbb{C}} W_N \ge \binom{3M + 2}{2} = \frac{(3M+1)(3M+2)}{2} = \frac{9M^2 + 9M + 2}{2} > 3M^2 + 1 = N + 1,$$
contradicting $\dim_{\mathbb{C}} W_N \le N + 1$. Therefore $f$ and $g$ are algebraically dependent over $\mathbb{C}$.

Finally, since functional independence of polynomials at a generic point in characteristic $0$ is equivalent to algebraic independence, and any integrable system on $\mathbb{R}^n$ or $\mathbb{C}^n$ requires $k = \frac{1}{2}(n + \operatorname{corank} A) \ge \lceil n/2 \rceil \ge 2$ (as $n \ge 3$) algebraically independent commuting polynomials, no polynomial integrable system exists. $\blacksquare$

---

### 4.3 Proof of Theorem 2 (No Rational or Algebraic Integrable System in $n = 3$)

**Theorem 2.** *Let $n = 3$ and let $C = (c_{ij})_{1 \le i,j \le 3} \in M_3(\mathbb{C})$ be skew-symmetric such that $c_{12}, c_{13}, c_{23}$ are linearly independent over $\mathbb{Q}$. Let $L = \mathbb{C}(x_1, x_2, x_3)$ and let $\overline{L}$ be an algebraic closure of $L$, endowed with the unique extension of the derivations $\partial_i = \partial/\partial x_i$ and the bracket (1). If $f, g \in \overline{L}$ satisfy $\{f, g\} = 0$, then $f$ and $g$ are algebraically dependent over $\mathbb{C}$.*

*Proof.*
Suppose for contradiction that $f, g \in \overline{L}$ are algebraically independent over $\mathbb{C}$ and $\{f, g\} = 0$. Let $M := L(f, g) \subset \overline{L}$ (a finite separable extension of $L$) and $K := \mathbb{C}(f, g) \subset M$. Since $\operatorname{tr.deg}_{\mathbb{C}} M = \operatorname{tr.deg}_{\mathbb{C}} L = 3$ and $\operatorname{tr.deg}_{\mathbb{C}} K = 2$, we have $\operatorname{tr.deg}_K M = 1$.

In the $3$-dimensional $M$-vector space of Kähler differentials $\Omega^1_{M/\mathbb{C}} \cong M \otimes_L \Omega^1_{L/\mathbb{C}}$ with basis $\frac{dx_1}{x_1}, \frac{dx_2}{x_2}, \frac{dx_3}{x_3}$, set $\lambda = (\lambda_1, \lambda_2, \lambda_3) := (c_{23}, -c_{13}, c_{12})$ and
$$\omega := \lambda_1 \frac{dx_1}{x_1} + \lambda_2 \frac{dx_2}{x_2} + \lambda_3 \frac{dx_3}{x_3} \in \Omega^1_{M/\mathbb{C}}.$$
Expanding $df = \sum_{i=1}^3 (x_i \partial_i f)\frac{dx_i}{x_i}$ and $dg = \sum_{i=1}^3 (x_i \partial_i g)\frac{dx_i}{x_i}$, we have the exact determinant identity in $\Omega^3_{M/\mathbb{C}}$:
$$df \wedge dg \wedge \omega = \det \begin{pmatrix} x_1 \partial_1 f & x_2 \partial_2 f & x_3 \partial_3 f \\ x_1 \partial_1 g & x_2 \partial_2 g & x_3 \partial_3 g \\ c_{23} & -c_{13} & c_{12} \end{pmatrix} \frac{dx_1}{x_1} \wedge \frac{dx_2}{x_2} \wedge \frac{dx_3}{x_3} = \{f, g\}\,\frac{dx_1}{x_1} \wedge \frac{dx_2}{x_2} \wedge \frac{dx_3}{x_3} = 0.$$
Because $f, g$ are algebraically independent over $\mathbb{C}$ (in characteristic $0$), $df$ and $dg$ are $M$-linearly independent in $\Omega^1_{M/\mathbb{C}}$. Hence $df \wedge dg \wedge \omega = 0$ implies $\omega \in M \cdot df + M \cdot dg$. Passing to the relative differential module $\Omega^1_{M/K} = \Omega^1_{M/\mathbb{C}} / (M \cdot df + M \cdot dg)$, the image of $\omega$ vanishes:
$$\sum_{i=1}^3 \lambda_i \frac{d_{M/K} x_i}{x_i} = 0 \quad \text{in } \Omega^1_{M/K}. \tag{3}$$

Since $\operatorname{tr.deg}_K M = 1$ and $M$ is finite over $K(x_1, x_2, x_3)$, at least one coordinate $x_{i_0}$ is transcendental over $K$. Let $v_0 : K(x_{i_0})^\times \to \mathbb{Z}$ be the $x_{i_0}$-adic discrete valuation (trivial on $K^\times$, with $v_0(x_{i_0}) = 1$). Since $M / K(x_{i_0})$ is finite, $v_0$ extends to a discrete valuation $v : M^\times \to \mathbb{Z}$ (surjective onto $\mathbb{Z}$, trivial on $K^\times$) with $m_{i_0} := v(x_{i_0}) = e \ge 1$. Let $\widehat{M}_v$ be the $v$-adic completion of $M$ and $F := \mathcal{O}_v / \mathfrak{m}_v$ its residue field (a finite extension of $K$, hence $\mathbb{C} \subset K \subset F$). Since $\operatorname{char} K = 0$, Cohen's structure theorem for equicharacteristic-$0$ complete discrete valuation fields gives a $K$-algebra isomorphism $\widehat{M}_v \cong F((t))$ sending a uniformizer of $v$ to $t$.

The $F$-derivation $\frac{d}{dt} : F((t)) \to F((t))$ restricts to a $K$-derivation $D : M \to F((t))$. By the universal property of $\Omega^1_{M/K}$, $D$ factors through an $M$-linear map $\Omega^1_{M/K} \to F((t))$ sending $d_{M/K} z \mapsto D(z)$. Applying this map to (3) yields
$$\sum_{i=1}^3 \lambda_i \frac{x_i'(t)}{x_i(t)} = 0 \quad \text{in } F((t)).$$
Writing $x_i(t) = t^{m_i} u_i(t)$ with $m_i = v(x_i) \in \mathbb{Z}$ and $u_i(t) \in F[[t]]^\times$, we have $\frac{x_i'(t)}{x_i(t)} = \frac{m_i}{t} + \frac{u_i'(t)}{u_i(t)}$ with $\frac{u_i'(t)}{u_i(t)} \in F[[t]]$. Extracting the coefficient of $t^{-1}$ gives
$$\lambda_1 m_1 + \lambda_2 m_2 + \lambda_3 m_3 = 0 \quad \text{in } F.$$
Since $\mathbb{C} \subset F$ is a field embedding and $(m_1, m_2, m_3) \in \mathbb{Z}^3 \setminus \{0\}$ (as $m_{i_0} = e \ge 1$), this gives a nontrivial $\mathbb{Q}$-linear relation among $\lambda_1 = c_{23}$, $\lambda_2 = -c_{13}$, $\lambda_3 = c_{12}$ in $\mathbb{C}$, contradiction. $\blacksquare$

---

### 4.4 Proof of Theorem 3a (Explicit $\mathbb{Z}$-Coefficient Bracket in $n = 3$)

Let $P_3(t) := t^3 + t^2 - 2t - 1 \in \mathbb{Z}[t]$.
1. **Three distinct real roots:** $P_3(-2) = -1 < 0$, $P_3(-1) = 1 > 0$, $P_3(0) = -1 < 0$, $P_3(2) = 7 > 0$. By the Intermediate Value Theorem, $P_3$ has three distinct real roots $\alpha_1, \alpha_2, \alpha_3 \in \mathbb{R}$.
2. **Irreducibility & cyclic Galois structure:** Modulo $2$, $P_3(t) \equiv t^3 + t^2 + 1$ has no roots in $\mathbb{F}_2$ ($P_3(0) \equiv P_3(1) \equiv 1$), so $P_3$ is irreducible over $\mathbb{Q}$. In $K = \mathbb{Q}[\alpha_1] \cong \mathbb{Q}[a]/(a^3 + a^2 - 2a - 1)$, direct polynomial reduction verifies that $\alpha_2 := \alpha_1^2 - 2$ and $\alpha_3 := 1 - \alpha_1 - \alpha_1^2$ satisfy $P_3(\alpha_2) = P_3(\alpha_3) = 0$ and $\alpha_2^2 - 2 = \alpha_3$, $\alpha_3^2 - 2 = \alpha_1$, so $K/\mathbb{Q}$ is Galois with cyclic Galois group $\mathbb{Z}/3\mathbb{Z} = \langle \sigma \rangle$ acting by $\sigma(\alpha_1) = \alpha_2 \mapsto \alpha_3 \mapsto \alpha_1$.
3. **$\mathbb{Q}$-linear independence of $(\alpha_1, \alpha_2, \alpha_3)$:** In the $\mathbb{Q}$-basis $\{1, \alpha_1, \alpha_1^2\}$ of $K$, the coordinate matrix of $\{\alpha_1, \alpha_2, \alpha_3\}$ is
   $$B = \begin{pmatrix} 0 & -2 & 1 \\ 1 & 0 & -1 \\ 0 & 1 & -1 \end{pmatrix}, \qquad \det B = -1 \neq 0.$$
   Thus $\{\alpha_1, \alpha_2, \alpha_3\}$ is a $\mathbb{Z}$-basis of $\mathbb{Z}[\alpha_1]$ and hence $\mathbb{Q}$-linearly independent; therefore $(7\alpha_1, -7\alpha_3, 7\alpha_2)$ are $\mathbb{Q}$-linearly independent.
4. **Linear isomorphism to log-canonical form:** Let $V_3 := \begin{pmatrix} 1 & \alpha_1 & \alpha_1^2 \\ 1 & \alpha_2 & \alpha_2^2 \\ 1 & \alpha_3 & \alpha_3^2 \end{pmatrix} \in \mathrm{GL}_3(\mathbb{R})$ (invertible Vandermonde matrix since $\alpha_1, \alpha_2, \alpha_3$ are distinct) and set $y = V_3 x$. Define $A^{(3)}(x) \in M_3(\mathbb{Z}[x_1, x_2, x_3])$ skew-symmetric with upper-triangular entries
   $$A^{(3)}_{12}(x) = -3 x_1^2 - 5 x_1 x_2 - 3 x_1 x_3 + 2 x_2^2 + x_2 x_3 + x_3^2,$$
   $$A^{(3)}_{13}(x) = -2 x_1^2 - x_1 x_2 - 2 x_1 x_3 - x_2^2 + 3 x_2 x_3 + 3 x_3^2,$$
   $$A^{(3)}_{23}(x) = x_1^2 - 3 x_1 x_2 + 8 x_1 x_3 - 3 x_2^2 + 2 x_2 x_3 + 9 x_3^2.$$
   Direct exact polynomial arithmetic in $K[x_1, x_2, x_3]$ (independently verified in `verify.py`) proves the identity
   $$V_3 A^{(3)}(x) V_3^\top = \operatorname{diag}(y_1, y_2, y_3)\, (7 C^{(3)})\, \operatorname{diag}(y_1, y_2, y_3), \qquad C^{(3)} = \begin{pmatrix} 0 & \alpha_1 & -\alpha_3 \\ -\alpha_1 & 0 & \alpha_2 \\ \alpha_3 & -\alpha_2 & 0 \end{pmatrix}.$$
   Therefore:
   - $A^{(3)}$ is linearly isomorphic over $\mathbb{R}$ to the log-canonical bracket $\{y_i, y_j\} = (7 C^{(3)})_{ij} y_i y_j$, so it automatically satisfies the Jacobi identity (also directly verified over $\mathbb{Z}[x_1,x_2,x_3]$) and has generic rank $2$ (corank $1$; indeed $\operatorname{rank} A^{(3)}(1,0,0) = 2$).
   - Since $y = V_3 x$ induces a $\mathbb{C}$-algebra automorphism of $\mathbb{C}[x_1, x_2, x_3]$ and of $\overline{\mathbb{C}(x_1, x_2, x_3)}$, Theorem 2 applies immediately: **no two algebraically independent algebraic functions (in particular, no two polynomials or rational functions) over $\mathbb{C}$ commute under $A^{(3)}$**. $\blacksquare$

---

### 4.5 Proof of Theorem 3b (Explicit $\mathbb{Z}$-Coefficient Generically Symplectic Bracket in $n = 4$)

Let $P_4(t) := t^4 - 4t^2 - t + 1 \in \mathbb{Z}[t]$ and let its companion matrix be
$$T := \begin{pmatrix} 0 & 0 & 0 & -1 \\ 1 & 0 & 0 & 1 \\ 0 & 1 & 0 & 4 \\ 0 & 0 & 1 & 0 \end{pmatrix} \in M_4(\mathbb{Z}).$$
Define the **companion-wedge** homogeneous quadratic tensor $A^{(4)}(x) \in M_4(\mathbb{Z}[x_1, x_2, x_3, x_4])$ by
$$A^{(4)}(x) := (T x) x^\top - x (T x)^\top + (T^2 x)(T^3 x)^\top - (T^3 x)(T^2 x)^\top. \tag{4}$$
Explicitly, its six upper-triangular entries are:
$$\begin{aligned}
A^{(4)}_{12}(x) &= -x_1^2 - x_1 x_4 - 2 x_2 x_4 + x_3^2 - 4 x_4^2, \\
A^{(4)}_{13}(x) &= x_2 x_4 - x_3^2 + 4 x_4^2, \\
A^{(4)}_{14}(x) &= -2 x_1 x_3 + x_2^2 + 8 x_2 x_4 - 4 x_3^2 - x_3 x_4 + 15 x_4^2, \\
A^{(4)}_{23}(x) &= -x_1 x_2 + 2 x_1 x_3 - 4 x_1 x_4 - x_2^2 - 9 x_2 x_4 + 5 x_3^2 - 19 x_4^2, \\
A^{(4)}_{24}(x) &= x_1 x_3 - x_2^2 - 8 x_2 x_4 + 4 x_3^2 + x_3 x_4 - 16 x_4^2, \\
A^{(4)}_{34}(x) &= x_1^2 + 8 x_1 x_3 + 2 x_1 x_4 - 4 x_2^2 - x_2 x_3 - 30 x_2 x_4 + 15 x_3^2 + 4 x_3 x_4 - 55 x_4^2.
\end{aligned}$$

**Step 1 (Galois group $\operatorname{Gal}(P_4 / \mathbb{Q}) \cong S_4$ and four distinct real roots).**
- *Four distinct real roots:* $P_4(-2) = 3 > 0$, $P_4(-1) = -1 < 0$, $P_4(0) = 1 > 0$, $P_4(1) = -3 < 0$, $P_4(3) = 43 > 0$. By IVT, $P_4$ has four distinct real roots $\alpha_1 < \alpha_2 < \alpha_3 < \alpha_4 \in \mathbb{R}$.
- *Irreducibility over $\mathbb{Q}$:* Modulo $2$, $P_4(t) \equiv t^4 + t + 1 \in \mathbb{F}_2[t]$ has no roots in $\mathbb{F}_2$ ($P_4(0) \equiv P_4(1) \equiv 1$), and is not the square of the unique irreducible quadratic $t^2 + t + 1$ over $\mathbb{F}_2$ since $(t^2 + t + 1)^2 = t^4 + t^2 + 1 \neq t^4 + t + 1$. Thus $P_4$ is irreducible over $\mathbb{F}_2$, hence over $\mathbb{Q}$.
- *Discriminant is a non-square:* For $t^4 + p t^2 + q t + r$ with $(p, q, r) = (-4, -1, 1)$,
  $$\operatorname{disc}(P_4) = 256 r^3 - 128 p^2 r^2 + 144 p q^2 r - 27 q^4 + 16 p^4 r - 4 p^3 q^2 = 1957.$$
  Since $1957 \equiv 5 \pmod 8$ and squares modulo $8$ are in $\{0, 1, 4\}$, $\operatorname{disc}(P_4)$ is not a square in $\mathbb{Q}$.
- *Cubic resolvent is irreducible:* With elementary symmetric polynomials $(e_1, e_2, e_3, e_4) = (0, -4, 1, 1)$ of the roots, the cubic resolvent (minimal polynomial of $u_1 = \alpha_1\alpha_2 + \alpha_3\alpha_4$, $u_2 = \alpha_1\alpha_3 + \alpha_2\alpha_4$, $u_3 = \alpha_1\alpha_4 + \alpha_2\alpha_3$) is
  $$R(u) = u^3 - e_2 u^2 + (e_1 e_3 - 4 e_4) u - (e_1^2 e_4 - 4 e_2 e_4 + e_3^2) = u^3 + 4 u^2 - 4 u - 17.$$
  Modulo $3$, $R(u) \equiv u^3 + u^2 + 2u + 1$ satisfies $R(0) \equiv 1$, $R(1) \equiv 2$, $R(2) \equiv 2 \pmod 3$, so $R(u)$ has no roots in $\mathbb{F}_3$ and is therefore irreducible over $\mathbb{Q}$.
- *Conclusion:* An irreducible quartic over $\mathbb{Q}$ with irreducible cubic resolvent and non-square discriminant has Galois group $S_4$ over $\mathbb{Q}$.

**Step 2 (Exact diagonalization to log-canonical form, Jacobi identity, and generic symplecticity).**
Let $V_4 \in \mathrm{GL}_4(\mathbb{R})$ be the Vandermonde matrix with $(V_4)_{ik} = \alpha_i^{k-1}$ ($1 \le i, k \le 4$), and set $D := \operatorname{diag}(\alpha_1, \alpha_2, \alpha_3, \alpha_4)$. For each $i \in \{1, 2, 3, 4\}$, multiplying the $i$-th row $(1, \alpha_i, \alpha_i^2, \alpha_i^3)$ on the right by $T$ gives
$$(1, \alpha_i, \alpha_i^2, \alpha_i^3)\, T = (\alpha_i, \alpha_i^2, \alpha_i^3, -1 + \alpha_i + 4\alpha_i^2) = (\alpha_i, \alpha_i^2, \alpha_i^3, \alpha_i^4) = \alpha_i (1, \alpha_i, \alpha_i^2, \alpha_i^3),$$
because $P_4(\alpha_i) = 0$. Hence $V_4 T = D V_4$, and by induction $V_4 T^k = D^k V_4$ for all $k \ge 0$.
In the real linear coordinates $y = V_4 x$, the transformed bracket matrix is
$$V_4 A^{(4)}(x) V_4^\top = (D y) y^\top - y (D y)^\top + (D^2 y)(D^3 y)^\top - (D^3 y)(D^2 y)^\top.$$
Its $(i, j)$-entry is
$$\{y_i, y_j\} = c_{ij} y_i y_j, \qquad c_{ij} := (\alpha_i - \alpha_j) + (\alpha_i^2 \alpha_j^3 - \alpha_i^3 \alpha_j^2). \tag{5}$$
By Lemma 4.1(1), $A^{(4)}$ is a genuine homogeneous quadratic Poisson bracket on $\mathbb{R}^4$ (Jacobi identity holds identically).

Moreover, let $C = (c_{ij})_{1 \le i, j \le 4}$. Letting $u_k := (\alpha_1^k, \alpha_2^k, \alpha_3^k, \alpha_4^k)^\top$ denote the $(k+1)$-th column of $V_4$, we have $C = (u_1 u_0^\top - u_0 u_1^\top) + (u_2 u_3^\top - u_3 u_2^\top) = V_4 J_0 V_4^\top$, where
$$J_0 = \begin{pmatrix} 0 & -1 & 0 & 0 \\ 1 & 0 & 0 & 0 \\ 0 & 0 & 0 & 1 \\ 0 & 0 & -1 & 0 \end{pmatrix}, \qquad \det J_0 = 1.$$
Therefore $\det C = (\det V_4)^2 \det J_0 = (\det V_4)^2 = \operatorname{disc}(P_4) = 1957 \neq 0$, and
$$\det A^{(4)}(x) = (\det V_4)^{-2} \det\bigl(V_4 A^{(4)}(x) V_4^\top\bigr) = (\det V_4)^{-2} (\det C) \prod_{i=1}^4 y_i^2 = \left(\prod_{i=1}^4 y_i\right)^2 = N(x)^2,$$
where $N(x) = \prod_{i=1}^4 (x_1 + \alpha_i x_2 + \alpha_i^2 x_3 + \alpha_i^3 x_4) = \det(x_1 I + x_2 T + x_3 T^2 + x_4 T^3) \in \mathbb{Z}[x_1, x_2, x_3, x_4]$. In particular, $\det A^{(4)}(1, 0, 0, 0) = N(1, 0, 0, 0)^2 = 1 \neq 0$, so $A^{(4)}$ has generic rank $4$ (**generically symplectic**, $\operatorname{corank} A^{(4)} = 0$).

**Step 3 (Purely algebraic proof that $\{c_{ij} : 1 \le i < j \le 4\}$ are $\mathbb{Q}$-linearly independent).**
Let $L = \mathbb{Q}(\alpha_1, \alpha_2, \alpha_3, \alpha_4)$ be the splitting field of $P_4$, with Galois group $S_4$ permuting the roots $\alpha_1, \alpha_2, \alpha_3, \alpha_4$. Consider the $6$-dimensional $\mathbb{Q}$-vector space $\Lambda^2(\mathbb{Q}^4)$ with basis $\{e_i \wedge e_j : 1 \le i < j \le 4\}$ and natural $S_4$-action $\sigma(e_i \wedge e_j) = e_{\sigma(i)} \wedge e_{\sigma(j)}$. Define the $S_4$-equivariant $\mathbb{Q}$-linear map
$$\Phi : \Lambda^2(\mathbb{Q}^4) \to L, \qquad \Phi(e_i \wedge e_j) := c_{ij} = (\alpha_i - \alpha_j) + (\alpha_i^2 \alpha_j^3 - \alpha_i^3 \alpha_j^2).$$
As an $S_4$-representation over $\mathbb{Q}$, $\mathbb{Q}^4 = \mathbf{1} \oplus V_{\mathrm{std}}$, where $\mathbf{1} = \operatorname{span}(e_1 + e_2 + e_3 + e_4)$ and $V_{\mathrm{std}} = \{\sum a_i e_i : \sum a_i = 0\} \cong V_{(3,1)}$. Taking exterior squares yields the decomposition into two $3$-dimensional representations:
$$\Lambda^2(\mathbb{Q}^4) \cong (\mathbf{1} \otimes V_{\mathrm{std}}) \oplus \Lambda^2(V_{\mathrm{std}}) \cong V_{(3,1)} \oplus V_{(2,1,1)},$$
where $V_{(2,1,1)} \cong V_{(3,1)} \otimes \operatorname{sgn}$. Direct character evaluation over the $24$ elements of $S_4$ verifies $\langle \chi_{(3,1)}, \chi_{(3,1)} \rangle = \langle \chi_{(2,1,1)}, \chi_{(2,1,1)} \rangle = 1$ and $\langle \chi_{(3,1)}, \chi_{(2,1,1)} \rangle = 0$, so $V_{(3,1)}$ and $V_{(2,1,1)}$ are **irreducible and non-isomorphic** over $\mathbb{Q}$ (even over $\mathbb{C}$).

Since $\ker \Phi \subset \Lambda^2(\mathbb{Q}^4)$ is an $S_4$-subrepresentation, the only possibilities for $\ker \Phi$ are $\{0\}$, $V_{(3,1)}$, $V_{(2,1,1)}$, and $\Lambda^2(\mathbb{Q}^4)$. Thus $\Phi$ is injective (equivalently, $\{c_{ij} : 1 \le i < j \le 4\}$ are $\mathbb{Q}$-linearly independent) if and only if $\Phi$ does not vanish identically on $V_{(3,1)}$ and does not vanish identically on $V_{(2,1,1)}$.

1. **Non-vanishing on $V_{(3,1)} = \mathbf{1} \wedge V_{\mathrm{std}}$:**
   Take $u := (e_1 + e_2 + e_3 + e_4) \wedge (e_1 - \frac{1}{4}\sum_{j=1}^4 e_j) = -(e_1 \wedge e_2 + e_1 \wedge e_3 + e_1 \wedge e_4) \in V_{(3,1)}$.
   By Newton's identities for $P_4(t) = t^4 - 4t^2 - t + 1$ ($e_1 = 0, e_2 = -4, e_3 = 1, e_4 = 1$), the power sums $s_k = \sum_{j=1}^4 \alpha_j^k$ are $s_0 = 4$, $s_1 = 0$, $s_2 = 8$, $s_3 = 3$. Hence
   $$\Phi(-u) = \sum_{j=1}^4 c_{1j} = 4\alpha_1 - s_1 + \alpha_1^2 s_3 - \alpha_1^3 s_2 = 4\alpha_1 + 3\alpha_1^2 - 8\alpha_1^3.$$
   Since $P_4$ is irreducible of degree $4$, $\{1, \alpha_1, \alpha_1^2, \alpha_1^3\}$ is $\mathbb{Q}$-linearly independent, so $\Phi(u) \neq 0$.

2. **Non-vanishing on $V_{(2,1,1)} = \Lambda^2(V_{\mathrm{std}})$:**
   Take $w := (e_1 - e_2) \wedge (e_3 - e_4) = e_1 \wedge e_3 - e_1 \wedge e_4 - e_2 \wedge e_3 + e_2 \wedge e_4 \in V_{(2,1,1)}$.
   Using $\alpha_3 + \alpha_4 = -(\alpha_1 + \alpha_2)$ (since $s_1 = 0$), direct algebraic factorization yields:
   $$\begin{aligned}
   \Phi(w) &= c_{13} - c_{14} - c_{23} + c_{24} \\
   &= (\alpha_1^2 - \alpha_2^2)(\alpha_3^3 - \alpha_4^3) - (\alpha_1^3 - \alpha_2^3)(\alpha_3^2 - \alpha_4^2) \\
   &= (\alpha_1 - \alpha_2)(\alpha_3 - \alpha_4)\bigl[(\alpha_1 + \alpha_2)(\alpha_3^2 + \alpha_3\alpha_4 + \alpha_4^2) - (\alpha_1^2 + \alpha_1\alpha_2 + \alpha_2^2)(\alpha_3 + \alpha_4)\bigr] \\
   &= (\alpha_1 - \alpha_2)(\alpha_3 - \alpha_4)(\alpha_1 + \alpha_2)\bigl(s_2 + \alpha_1\alpha_2 + \alpha_3\alpha_4\bigr) \\
   &= (\alpha_1 - \alpha_2)(\alpha_3 - \alpha_4)(\alpha_1 + \alpha_2)(8 + u_1),
   \end{aligned}$$
   where $u_1 = \alpha_1\alpha_2 + \alpha_3\alpha_4$ is a root of the cubic resolvent $R(u) = u^3 + 4u^2 - 4u - 17$.
   Now check each factor:
   - $\alpha_1 - \alpha_2 \neq 0$ and $\alpha_3 - \alpha_4 \neq 0$ (distinct roots);
   - $\alpha_1 + \alpha_2 \neq 0$ (if $\alpha_2 = -\alpha_1$, then $0 = P_4(\alpha_1) - P_4(-\alpha_1) = -2\alpha_1 \implies \alpha_1 = 0$, contradicting $P_4(0) = 1 \neq 0$);
   - $8 + u_1 \neq 0$ (since $R(u)$ is irreducible of degree $3$ over $\mathbb{Q}$, $u_1 \notin \mathbb{Q}$; directly, $R(-8) = -241 \neq 0$).
   Therefore $\Phi(w) \neq 0$.

Consequently, $\ker \Phi = \{0\}$, so $\{c_{ij} : 1 \le i < j \le 4\}$ are $\mathbb{Q}$-linearly independent.

**Step 4 (Conclusion).**
Because $y = V_4 x$ is a real linear isomorphism transforming $A^{(4)}(x)$ to the log-canonical bracket (5) with $\mathbb{Q}$-linearly independent $\{c_{ij} : 1 \le i < j \le 4\}$, Theorem 1 implies that **no two algebraically independent polynomials $f, g \in \mathbb{C}[x_1, x_2, x_3, x_4]$ satisfy $\{f, g\} = 0$**. Since $\operatorname{corank} A^{(4)} = 0$, a polynomial integrable system would require $\frac{1}{2}(4 + 0) = 2$ algebraically independent commuting polynomials; hence none exists. $\blacksquare$

**Remark (Higher Even Dimensions $n = 2m \ge 4$).** The exact same companion-wedge construction $A^{(2m)}(x) = \sum_{k=0}^{m-1} \bigl((T^{2k+1} x)(T^{2k} x)^\top - (T^{2k} x)(T^{2k+1} x)^\top\bigr)$ for any totally real $S_{2m}$-polynomial $P \in \mathbb{Z}[t]$ yields an explicit generically symplectic $\mathbb{Z}$-coefficient quadratic Poisson bracket on $\mathbb{R}^{2m}$ with $\det A^{(2m)}(x) = N(x)^2$ and $\Lambda^2(\mathbb{Q}^{2m}) = V_{(2m-1,1)} \oplus V_{(2m-2,1,1)}$, extending Theorem 3b to all even dimensions $2m \ge 4$.

---

## 5. Lean 4 Formalization Blueprint

*(Note: No Lean/Lake commands were executed during this strike due to quiet hours.)*

The proof of **Theorem 1** is exceptionally well-suited for full Lean 4 / Mathlib formalization with zero heavy algebraic geometry:
1. **Bracket definition (`LogCanonicalBracket`):** Define `logCanonicalBracket (C : Matrix (Fin n) (Fin n) ℂ) (f g : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ` via `∑ i, ∑ j, C i j • (X i * X j * pderiv i f * pderiv j g)`.
2. **Lemma 4.1:** Prove `monomial_bracket` (`{monomial α 1, monomial β 1} = (∑ i, ∑ j, C i j * α i * β j) • monomial (α + β) 1`) using `MvPolynomial.pderiv_monomial`, and deduce `jacobi` by bilinearity/trilinearity via `MvPolynomial.induction_on`.
3. **Steps 2–3 (`extremal_collinear`):** Given `ℓ : Fin n → ℝ` with unique maximum on `f.support` and `g.support`, extract `coeff (α₀ + β₀) (logCanonicalBracket C f g) = 0`, apply `LinearIndependent ℚ (fun p : {p : Fin n × Fin n // p.1 < p.2} => C p.1 p.2)` to deduce `α₀ i * β₀ j = α₀ j * β₀ i`, and use `Finset.gcd` / Bézout's identity (`Int.gcd_eq_gcd_ab` generalized to `Fin n`) to produce primitive `v : Fin n → ℕ` and positive `m_f, m_g`.
4. **Steps 4–6 (`no_alg_indep_commuting`):**
   - Existence of `ℓ₀ ∈ {ℓ | ∀ i, 0 < ℓ i} \ B(S)` and open neighborhood `U`: elementary finite-union-of-hyperplanes avoidance (e.g., choosing `ℓ₀` on a moment curve `(1, t, t^2, ..., t^{n-1})` with `t > 0` avoiding finitely many polynomial roots — **completely avoids topology/Baire category!!**).
   - *Tip for Lean 4:* Replacing open-set perturbation by the explicit **moment curve** `ℓ(t) = (1, t, t^2, ..., t^{n-1})` makes Step 4 and Step 5 **100% algebraic/real-analysis-free**! Indeed, for any finite set `S`, `t ↦ ∑ i, (α i - α' i) t^i` is a nonzero polynomial in `t` with finitely many roots, so an open interval `(t₀ - δ, t₀ + δ) ⊂ (0, ∞)` avoids `B(S_f)` and within it we pick `t₁` avoiding the finite root set of `B(S_h)`!
   - Define `W_N : Submodule ℂ (MvPolynomial (Fin n) ℂ)` and `Ψ_N : W_N →ₗ[ℂ] (Fin (N + 1) → ℂ)`. Prove `Function.Injective Ψ_N`, apply `LinearMap.finrank_le_finrank_of_injective` to get `Module.finrank ℂ W_N ≤ N + 1`, and contradict `AlgebraicIndependent ℂ ![f, g]` at `N = 3 * (max m_f m_g)^2`.
5. **Theorem 3a & 3b:** For `A^{(3)}` and `A^{(4)}`, the exact matrix identities and Jacobi identities are finite `MvPolynomial` / `Matrix` equalities decidable by `ring` / `decide`, while irreducibility over `ZMod 2` and `ZMod 3` is `decide`, leaving only `S_4` representation theory / `Polynomial.Gal` (all present in Mathlib via `Polynomial.Gal.galActionHom` and character orthogonality) to transfer Theorem 1 to `A^{(4)}`.

---

## 6. Verification Summary

Ran `python -O -W error verify.py` (stdlib-only, zero bare `assert`, 100% exact `Fraction`/integer polynomial arithmetic):
- Suite 1: Verified finite dimension inequality $(3M+1)(3M+2)/2 > 3M^2 + 1$ for $M = 1\dots 200$, exact Jacobi identity in $n = 3, 4, 5$, and exact formal centralizer dimensions for $\mathbb{Q}$-linearly independent $\{c_{ij}\}$.
- Suite 2: Verified exact symbolic 3D Kähler determinant identity $\{f, g\} = \det(Ef, Eg, (c_{23}, -c_{13}, c_{12}))$.
- Suite 3: Verified $P_3(t) = t^3 + t^2 - 2t - 1$ real roots, $\mathbb{F}_2$-irreducibility, cyclic Galois action, $\det B = -1$, exact Jacobi identity and rank $2$ of $A^{(3)}$, exact matrix identity $V_3 A^{(3)} V_3^\top = \operatorname{diag}(y)(7 C^{(3)})\operatorname{diag}(y)$ in $K[x_1,x_2,x_3]$, and centralizer of $x_1$ in degree $\le 4$ having exact dimension $5/35$.
- Suite 4: Verified $P_4(t) = t^4 - 4t^2 - t + 1$ real roots, $\mathbb{F}_2$-irreducibility, $\operatorname{disc} = 1957 \equiv 5 \pmod 8$, cubic resolvent $R(u) = u^3+4u^2-4u-17$ irreducible mod $3$, $S_4$ character orthogonality for $\Lambda^2(\mathbb{Q}^4) = V_{(3,1)} \oplus V_{(2,1,1)}$, Newton power sums, symbolic factorization of $\Phi(w)$, exact integer coefficients, exact Jacobi identity on all 4 triples, and exact symbolic identity $\det A^{(4)}(x) = N(x)^2$ with $\det A^{(4)}(1,0,0,0) = 1$.
- Suite 5: Verified centralizer of $x_1$ under $A^{(4)}$ in $\mathbb{Q}[x_1,x_2,x_3,x_4]_{\le 3}$ has exact dimension $4/35$ ($\operatorname{span}\{1, x_1, x_1^2, x_1^3\}$).
- Result: **Exit code 0, ALL 5 VERIFICATION SUITES PASSED.**

---

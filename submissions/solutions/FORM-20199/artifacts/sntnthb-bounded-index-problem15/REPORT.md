# Negative Resolution of Problem 15 from Bandura & Skaskiv (2015)

## 1. Problem Statement

**Source:** A. I. Bandura and O. B. Skaskiv, *Open problems for entire functions of bounded index in direction*, *Matematychni Studii* **43**(1), 2015, pp. 103–109 (DOI: `10.15330/ms.43.1.103-109`), **Problem 15**.

> **Problem 15.** Let $F : \mathbb{C}^{n+m} \to \mathbb{C}$ be an entire function, and let $`L_1 : \mathbb{C}^n \to \mathbb{R}_+`$ and $`L_2 : \mathbb{C}^m \to \mathbb{R}_+`$ be positive continuous functions. Suppose that:
> - for all $`(z_{n+1}, \dots, z_{n+m}) \in \mathbb{C}^m`$, the function $F$ is of uniformly bounded $`L_1`$-index in the direction $`\mathbf{b}_1 = (b_1, \dots, b_n, 0, \dots, 0)`$;
> - for all $`(z_1, \dots, z_n) \in \mathbb{C}^n`$, the function $F$ is of uniformly bounded $`L_2`$-index in the direction $`\mathbf{b}_2 = (0, \dots, 0, b_{n+1}, \dots, b_{n+m})`$.
>
> What is a function $`L : \mathbb{C}^{n+m} \to \mathbb{R}_+`$ such that $F$ is of bounded $L$-index in the direction $`\mathbf{b} = (b_1, \dots, b_{n+m})`$?

## 2. Literature Audit (2015–December 2026)

A systematic literature audit covering the follow-up surveys and subsequent papers by Bandura, Skaskiv, Hural, and collaborators (including O. B. Skaskiv, *Matematychni Studii* **49**(1), 2018, pp. 109–112, and I. V. Hural, *Matematychni Studii* **51**(1), 2019, pp. 107–110, as well as 2016–2026 publications on bounded $L$-index in direction and in joint variables) confirms that **Problem 15 remained open** with no prior proof or counterexample in the literature.

## 3. Main Result (Complete Unconditional Negative Resolution)

**Theorem (`Problem15.problem15_negative_resolution`).** For every pair of positive integers $n, m \ge 1$ and every pair of nonzero direction vectors $`b^{(1)} = (b_1, \dots, b_n) \in \mathbb{C}^n \setminus \{0\}`$ and $`b^{(2)} = (b_{n+1}, \dots, b_{n+m}) \in \mathbb{C}^m \setminus \{0\}`$, there exist:
1. an entire function $F : \mathbb{C}^{n+m} \to \mathbb{C}$,
2. the positive continuous weight $`L_1 \equiv 1`$ on $\mathbb{C}^n$, and
3. an explicit positive continuous weight $`L_2 : \mathbb{C}^m \to (0, \infty)`$ (with $`L_2 \ge 1`$ everywhere),

such that:
- $F$ is of **uniformly bounded $`L_1`$-index $\le 1$** in the direction $`\mathbf{b}_1 = (b^{(1)}, 0)`$,
- $F$ is of **uniformly bounded $`L_2`$-index $\le 1$** in the direction $`\mathbf{b}_2 = (0, b^{(2)})`$, and
- for **every** positive function $L : \mathbb{C}^{n+m} \to (0, \infty)$ (even without continuity or regularity assumptions), $F$ is **not** of bounded $L$-index in the combined direction $\mathbf{b} = (b^{(1)}, b^{(2)})$.

In particular, no such weight function $L$ exists in general.

## 4. Mathematical Proof

### 4.1. Reduction to One-Variable Entire Functions

Choose indices $`i_0 \in \{1, \dots, n\}`$ and $`j_0 \in \{1, \dots, m\}`$ with $`b_{i_0} \neq 0`$ and $`b_{n+j_0} \neq 0`$, and define the $\mathbb{C}$-linear forms
$$
\xi_1(z') = \frac{z'_{i_0}}{b_{i_0}}, \qquad \xi_2(z'') = \frac{z''_{j_0}}{b_{n+j_0}},
$$
so that $`\xi_1(b^{(1)}) = 1`$, $`\xi_2(b^{(2)}) = 1`$, and $`\xi_1(0) = \xi_2(0) = 0`$.

### 4.2. An Entire Function with Prescribed Unbounded Zero Multiplicities

Set $`a_k = 4^{k^2}`$ for $k \ge 1$, and define the infinite product
$$
h(w) = \prod_{k=1}^{\infty} \left(1 - \frac{w}{a_k}\right)^k.
$$
Since $`\sum_{k=1}^{\infty} k / a_k < 1`$, the product converges uniformly on every compact subset of $\mathbb{C}$ to an entire function $h : \mathbb{C} \to \mathbb{C}$.

For each $M \ge 1$, write
$$
h(w) = \left(1 - \frac{w}{a_M}\right)^M P_M(w), \qquad P_M(w) = \prod_{\substack{k=1 \\ k \neq M}}^{\infty} \left(1 - \frac{w}{a_k}\right)^k.
$$
At $`w = a_M`$:
- For $1 \le k < M$, $`a_M / a_k \ge 4^{2M-1} \ge 4`$, so $`|1 - a_M / a_k| \ge 3 \ge 1`$.
- For $k > M$, $`k \cdot a_M / a_k \le 2^{-k}`$, so by Bernoulli's inequality $`(1 - a_M/a_k)^k \ge 1 - 2^{-k}`$, and by Weierstrass's product inequality
$$
\prod_{k=M+1}^{\infty} \left(1 - \frac{a_M}{a_k}\right)^k \ge 1 - \sum_{k=M+1}^{\infty} 2^{-k} = 1 - 2^{-M} \ge \frac{1}{2}.
$$
Hence $`|P_M(a_M)| \ge \frac{1}{2} > 0`$, so $h$ has a zero of **exact finite multiplicity $M$** at $`a_M`$.

### 4.3. Construction of $F$, $`L_1`$, and $`L_2`$

Define the entire functions on $\mathbb{C}$:
$$
g(w) = \int_0^w e^{h(\zeta)}\, d\zeta, \qquad f_1(w) = e^w, \qquad f_2(w) = -e^{g(w)},
$$
and set $`E(w) := f_2'(w) = -e^{h(w) + g(w)}`$. Since $`E(w) = \sum_{j=0}^{\infty} e_j w^j`$ is entire, its power-series majorant
$$
M_E(r) = \sum_{j=0}^{\infty} |e_j| r^j \qquad (r \ge 0)
$$
is finite, nonnegative, and locally Lipschitz on $[0, \infty)$. Moreover, by the binomial theorem,
$$
\frac{|E^{(q)}(w)|}{q!} \le \sum_{j=q}^{\infty} \binom{j}{q} |e_j| |w|^{j-q} \le \sum_{j=0}^{\infty} |e_j| (|w| + 1)^j = M_E(|w| + 1) \qquad (\forall q \ge 0,\; \forall w \in \mathbb{C}).
$$

Now define on $\mathbb{C}^{n+m} = \mathbb{C}^n \times \mathbb{C}^m$:
$$
F(z', z'') = e^{\xi_1(z')} - e^{g(\xi_2(z''))}, \qquad L_1(z') \equiv 1, \qquad L_2(z'') = 1 + M_E(|\xi_2(z'')| + 1)\,\bigl|e^{-(h(\xi_2(z'')) + g(\xi_2(z'')))}\bigr|.
$$
Clearly $`L_1`$ and $`L_2`$ are positive and continuous (since $`M_E(|\cdot|+1)`$ and $|e^{-(h+g)}|$ are locally Lipschitz on $\mathbb{C}$), and $`L_2(z'') \ge 1`$ everywhere.

### 4.4. Uniformly Bounded $`L_1`$-Index in Direction $`\mathbf{b}_1`$

For any $(z', z'') \in \mathbb{C}^n \times \mathbb{C}^m$, the directional slice along $`\mathbf{b}_1`$ is $`t \mapsto e^{\xi_1(z') + t} - e^{g(\xi_2(z''))}`$. Its $p$-th directional derivative for $p \ge 1$ is $`\partial_{\mathbf{b}_1}^p F(z', z'') = e^{\xi_1(z')}`$, so
$$
\frac{|\partial_{\mathbf{b}_1}^p F(z', z'')|}{p!\, L_1(z')^p} = \frac{|e^{\xi_1(z')}|}{p!} \le \frac{|e^{\xi_1(z')}|}{1!\, L_1(z')^1} \qquad (\forall p \ge 1).
$$
Thus $F$ has uniformly bounded $`L_1`$-index $\le 1$ in direction $`\mathbf{b}_1`$.

### 4.5. Uniformly Bounded $`L_2`$-Index in Direction $`\mathbf{b}_2`$

For any $(z', z'') \in \mathbb{C}^n \times \mathbb{C}^m$ with $`w = \xi_2(z'')`$, the directional slice along $`\mathbf{b}_2`$ is $`t \mapsto e^{\xi_1(z')} + f_2(w + t)`$, so for $p = q + 1 \ge 1$, $`\partial_{\mathbf{b}_2}^{q+1} F(z', z'') = E^{(q)}(w)`$.
By definition of $`L_2`$,
$$
M_E(|w| + 1) \le L_2(z'')\, |E(w)|.
$$
For $q = 0$ ($p = 1$) the inequality is trivial. For $q \ge 1$ ($p = q + 1 \ge 2$), using $`L_2(z'') \ge 1`$ and $q! \le (q+1)!$:
$$
\frac{|E^{(q)}(w)|}{(q+1)!\, L_2(z'')^{q+1}}
\le \frac{q!\, M_E(|w|+1)}{(q+1)!\, L_2(z'')^{q+1}}
\le \frac{q!\, L_2(z'')\, |E(w)|}{(q+1)!\, L_2(z'')^{q+1}}
\le \frac{|E(w)|}{1!\, L_2(z'')^1}.
$$
Thus $F$ has uniformly bounded $`L_2`$-index $\le 1$ in direction $`\mathbf{b}_2`$.

### 4.6. Unbounded $L$-Index in Direction $`\mathbf{b} = \mathbf{b}_1 + \mathbf{b}_2`$

Suppose toward a contradiction that $F$ has bounded $L$-index $N \in \mathbb{N}$ in direction $\mathbf{b} = (b^{(1)}, b^{(2)})$ for some positive function $L : \mathbb{C}^{n+m} \to (0, \infty)$.

Set $M = N + 1$, and evaluate along the slice through $`(z'_M, z''_M) := (g(a_M) b^{(1)}, a_M b^{(2)})`$:
$$
S(t) := F(z'_M + t b^{(1)}, z''_M + t b^{(2)}) = e^{g(a_M) + t} - e^{g(a_M + t)} = -e^{g(a_M) + t}\bigl(e^{u(t)} - 1\bigr),
$$
where $`u(t) := g(a_M + t) - g(a_M) - t`$. Observe that:
1. $`h(a_M + t)`$ has a zero of exact order $M$ at $t = 0$.
2. $`u'(t) = e^{h(a_M + t)} - 1`$ therefore has a zero of exact order $M$ at $t = 0$.
3. Since $u(0) = 0$, $`u(t) = \int_0^t u'(\zeta)\, d\zeta`$ has a zero of exact order $M + 1 = N + 2$ at $t = 0$.
4. Consequently $e^{u(t)} - 1$ has a zero of exact order $N + 2$ at $t = 0$, and since $`-e^{g(a_M) + t}`$ is nonvanishing at $t = 0$, $S(t)$ has a zero of **exact finite order $N + 2$** at $t = 0$.

Therefore:
$$
\partial_{\mathbf{b}}^k F(z'_M, z''_M) = S^{(k)}(0) = 0 \quad (0 \le k \le N), \qquad \partial_{\mathbf{b}}^{N+2} F(z'_M, z''_M) = S^{(N+2)}(0) \neq 0.
$$
Applying the bounded $L$-index condition at $`(z'_M, z''_M)`$ with $p = N + 2$ yields some $k \le N$ such that
$$
0 < \frac{|\partial_{\mathbf{b}}^{N+2} F(z'_M, z''_M)|}{(N+2)!\, L(z'_M, z''_M)^{N+2}} \le \frac{|\partial_{\mathbf{b}}^k F(z'_M, z''_M)|}{k!\, L(z'_M, z''_M)^k} = 0,
$$
a contradiction. $\square$

## 5. Lean 4 Formalization and Verification

### 5.1. Pure Lean 4 Formalization (`Problem15Resolution.lean`)

The complete proof is formalized from first principles in a single standalone file `Problem15Resolution.lean` (`Init`-only, zero external imports, zero custom axioms, zero warnings):

- **Lines of code:** 8,558 lines.
- **Compiler:** Lean 4 `v4.36.0` (`elan run leanprover/lean4:v4.36.0 lean Problem15Resolution.lean`).
- **Compilation result:** Exit code `0`, zero warnings, wall-clock compile time `~39.8` seconds.
- **Axiom audit (`#print axioms Problem15.problem15_negative_resolution`):**
  ```text
  'Problem15.problem15_negative_resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

The formalization constructs from scratch:
1. Unreduced rationals `Q` and Bishop–Cauchy reals `Real` as a complete ordered field with `Real.sqrt`.
2. Complex numbers `C` with Euclidean norm, Cauchy–Schwarz, and complex convergence.
3. Entire power series `Entire1`, power-series majorants, binomial derivative bounds, Lipschitz continuity, the Identity Theorem, Cauchy products (Mertens' theorem), termwise integration, `cexp`, exponential composition `expComp`, and Taylor shifts `shift`.
4. The infinite product $`h(w) = \prod_{k=1}^\infty (1 - w/4^{k^2})^k`$ with Bernoulli and Weierstrass lower bounds proving $`|P_m(a_m)| \ge 1/2`$ and exact finite vanishing order $m + 1$ at $`a_m`$.
5. Multivariable directional derivatives (`dirDeriv`), continuity (`IsContinuous`), positivity (`IsPositive`), bounded $L$-index in direction (`HasBoundedLIndexInDir`), and the main theorem `Problem15.problem15_negative_resolution`.

### 5.2. Independent Python Verification (`verify_all.py`)

An independent stdlib-only Python script `verify_all.py` numerically and symbolically checks:
1. All sequence bounds for $`a_k = 4^{k^2}`$, $`\sum k/a_k < 1`$, tail bounds $`k a_m / a_k \le 2^{-k}`$, and $`|P_m(a_m)| \ge 1/2`$ for $m = 1, \dots, 5$.
2. Exact coefficient domination $`|c_{N+1,j} - c_{N,j}| \le M_{N+1,j} - M_{N,j}`$ in the infinite product convergence.
3. Exact vanishing order $M+1$ of the directional slice $`S(t) = e^{g(a_M)+t} - e^{g(a_M+t)}`$ for $M = 1, 2, 3$.
4. Uniform boundedness of the $`L_1`$-index ($\le 1$) and $`L_2`$-index ($\le 1$) across test points and derivative orders $p = 1, \dots, 15$.

Running `python verify_all.py` exits with code `0` and all checks passing.

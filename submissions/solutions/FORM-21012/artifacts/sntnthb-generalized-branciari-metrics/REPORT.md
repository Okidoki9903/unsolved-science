# Research Report: FORM-21012 (Generalized Branciari Metrics)

## 1. Source Specification and Literature Audit (Through December 2026)

- **Source Paper:** Aleksandar Kostić, *Generalized Branciari Metrics: Fixed Point Results and Open Problems*, European Journal of Pure and Applied Mathematics, Vol. 18, No. 4, Article 7116, pp. 1–10 (published November 5, 2025). DOI: `10.29020/nybg.ejpam.v18i4.7116`.
- **Citation & Follow-Up Audit (through December 2026):**
  - Crossref API (`is-referenced-by-count`): **0**.
  - OpenAlex API (`cited_by_count`): **0**.
  - Web and arXiv literature searches for `"Generalized Branciari Metrics"`, `"g.B.m.s."`, `"3-g.B.m.s."`, `"ν-g.B.m.s."`, and Kostić (2025) found **zero** published or preprint resolutions of any of the six open problems posed in Section 4 (p. 9).
  - All six open problems in Section 4 were genuinely open through December 2026.

## 2. Exact Verbatim Open Problems Resolved

### Open Problem 5 (Kostić 2025, Section 4, p. 9) — Completely Resolved

> 5. As in [4] we can further generalize g.B.m.s. by considering an extended "polygonal inequality" (for some $\nu \ge 3$) instead of (iii) in Definition 2.1 as follows:
>
> $$(\nu\text{-iii}) \quad 2 d(x_0, x_{\nu+1}) \le \sum_{i=0}^{\nu} \sum_{j=i+1}^{\nu+1} d(x_i, x_j) \text{ for all } x_0, x_1, \dots, x_\nu, x_{\nu+1} \in X$$
>
> such that $x\sb i \ne x\sb j$ for all $1 \le i < j \le \nu$ and $x\sb 1, \dots, x_\nu \in X \setminus \{x\sb 0, x\sb {\nu+1}\}$ (coefficient 2 is used for convenience, since the same term appears in the sum on the right-hand side). By analogy with [4], we will say that $(X, d)$ is a $\nu$-generalized Branciari metric space ($\nu$-g.B.m.s. in short) if it satisfies ($\nu$-iii) alongside (i) and (ii) of Definition 2.1.
>
> Our next open problem concerns proving Banach and Kannan fixed point theorems on $\nu$-g.B.m.s.

### Open Problem 6, Part 1 (Kostić 2025, Section 4, p. 9) — Disproved

> 6. Suzuki et al. [15] proved that every 3-generalized metric space is metrizable. Does the same hold for 3-g.B.m.s? More generally, prove Suzuki-type [16] metrization results for $\nu$-g.B.m.s.

(Part 1 — the question of whether every 3-g.B.m.s. is metrizable — is completely resolved in the negative for all $\nu \ge 2$. The general Suzuki-type metrization characterization for $\nu$-g.B.m.s. in Part 2 remains open.)

## 3. Main Mathematical Results

### 3.1 Generalized Lemma 2.1 (Uniqueness of Limits)

**Theorem (`unique_limit_of_cauchy_distinct`):** Let $(X, d)$ be a $\nu$-g.B.m.s. and let $\{x\sb n\}$ be a Cauchy sequence of pairwise distinct points in $X$. If $x\sb n \to x$ and $x\sb n \to y$, then $x = y$.

*Proof sketch:* Since $\{x\sb n\}$ is pairwise distinct, there exists $P$ such that $x\sb n \notin \{x, y\}$ for all $n \ge P$. Applying $(\nu\text{-iii})$ to $(x, x\sb N, x\sb {N+1}, \dots, x\sb {N+\nu-1}, y)$ for sufficiently large $N$ bounds $d(x, y)$ by a finite sum of at most $\nu^2 + 2\nu$ terms, each strictly less than $\delta = d(x, y) / (\nu^2 + 2\nu + 1)$, yielding a contradiction if $x \ne y$.

### 3.2 Banach Fixed Point Theorem on $\nu$-g.B.m.s. (Open Problem 5, Part A)

**Theorem (`banach_fixed_point_nu_gbms`):** Let $(X, d)$ be a nonempty complete $\nu$-g.B.m.s. and let $T : X \to X$ satisfy $d(Tx, Ty) \le q\, d(x, y)$ for all $x, y \in X$ and some $q \in [0, 1)$. Then $T$ has a unique fixed point $a \in X$, and $\lim\sb {n \to \infty} T^n x = a$ for every $x \in X$.

*Proof sketch:*
1. **Small-constant regime ($2q < 1$):** Set $S\sb q = \sum\sb {i=1}^{\nu} q^i$. Since $2q < 1$, $(1 - q) S\sb q = q - q^{\nu+1} \le q < 1 - q$, so $S\sb q < 1$. If the orbit $x\sb n = T^n x$ has no consecutive equal terms, then all $x\sb n$ are pairwise distinct. Letting $c = \sum\sb {0 \le i < j \le \nu} d(x\sb i, x\sb j)$ and $B = c / (1 - S\sb q)$, strong induction on $n$ using $(\nu\text{-iii})$ on $(x\sb 0, x\sb 1, \dots, x_\nu, x\sb n)$ gives $d(x\sb 0, x\sb n) \le c + \sum\sb {i=1}^{\nu} q^i d(x\sb 0, x\sb {n-i}) \le c + S\sb q B = B$ for all $n \ge 0$. Hence $d(x\sb n, x\sb m) \le q^n B \to 0$, so $\{x\sb n\}$ is Cauchy and converges to some $a \in X$. Both $a$ and $Ta$ are limits of the pairwise-distinct Cauchy sequence $\{x\sb {n+1}\}$, so $Ta = a$ by `unique_limit_of_cauchy_distinct`.
2. **General regime ($q \in [0, 1)$):** Choose $n\sb 0 \ge 1$ with $2 q^{n\sb 0} < 1$. Apply the small-constant regime to $T^{n\sb 0}$ to obtain a unique fixed point $a$ of $T^{n\sb 0}$; uniqueness forces $Ta = a$, and splitting $n = k n\sb 0 + r$ ($0 \le r < n\sb 0$) yields $T^n x \to a$ for all $x \in X$.

### 3.3 Kannan Fixed Point Theorem on $\nu$-g.B.m.s. — Sharp Threshold $q = 1/\nu$ (Open Problem 5, Parts B & C)

**Theorem (`kannan_fixed_point_nu_gbms` — Positive Regime $q < 1/\nu$):** Let $(X, d)$ be a nonempty complete $\nu$-g.B.m.s. ($\nu \ge 2$) and let $T : X \to X$ satisfy

$$d(Tx, Ty) \le q \bigl(d(x, Tx) + d(y, Ty)\bigr) \quad \text{for all } x, y \in X,$$

with $0 \le q$ and $\nu q < 1$ (i.e., $q \in [0, 1/\nu)$). Then $T$ has a unique fixed point $a \in X$, and $\lim\sb {n \to \infty} T^n x = a$ for every $x \in X$.

*Proof sketch:* With $r = q/(1 - q) \in [0, 1)$, we have $d(x\sb n, x\sb {n+1}) \le r^n d(x\sb 0, x\sb 1)$. Directly from the Kannan inequality, $d(x\sb n, x\sb m) \le q(d(x\sb {n-1}, x\sb n) + d(x\sb {m-1}, x\sb m)) \to 0$, so $\{x\sb n\}$ is Cauchy without using $(\nu\text{-iii})$, and completeness gives $x\sb n \to a$. Applying $(\nu\text{-iii})$ to $(a, x\sb N, \dots, x\sb {N+\nu-1}, Ta)$ and bounding each of the $\nu$ terms $d(x\sb {N+i}, Ta) \le q(d(x\sb {N+i-1}, x\sb {N+i}) + d(a, Ta))$ yields $(1 - \nu q)\, d(a, Ta) \le o(1)$. Since $1 - \nu q > 0$, we obtain $d(a, Ta) = 0$, hence $Ta = a$.

**Theorem (`kannan_counterexample_nu_gbms` — Sharp Failure for $q \ge 1/\nu$):** For every $\nu \ge 3$ and every $q$ with $1 \le \nu q$ and $q < 1$ (in particular every $q \in [1/\nu, 1/2)$), there exists a complete $\nu$-g.B.m.s. $(X, d)$ and a Kannan contraction $T : X \to X$ with constant $q$ that has **no fixed point**.

*Explicit construction:* Let $X = \{a, b\} \sqcup \{x\sb n : n \in \mathbb{N}\sb 0\}$, $\alpha = q^2 / 2$, and define $T(a) = b$, $T(b) = x\sb 0$, $T(x\sb n) = x\sb {n+1}$ (clearly fixed-point-free), with symmetric distance $d(u, u) = 0$ and:
- $d(a, b) = 1$,
- $d(b, x\sb n) = q$ for all $n \ge 0$,
- $d(a, x\sb n) = \alpha q^n$ for all $n \ge 0$,
- $d(x\sb n, x\sb m) = \alpha (q^n + q^m)$ for all $n \ne m$.

Key verification points:
- On $\{a\} \cup \{x\sb n\}$, $d$ is a standard star metric with $d(u, v) \le 2\alpha = q^2 < q$.
- For $(\nu\text{-iii})$: if $\{z\sb 0, z\sb {\nu+1}\} = \{a, b\}$, all $\nu$ intermediate points lie in $\{x\sb n\}$, contributing $\nu q \ge 1 = d(a, b)$; if $\{z\sb 0, z\sb {\nu+1}\} = \{b, x\sb n\}$, at least $\nu - 1 \ge 2$ intermediate points lie in $\{x\sb m\}$, contributing $\ge q = d(b, x\sb n)$; if $b$ is an intermediate point, $d(z\sb 0, b) \ge q > q^2 \ge d(z\sb 0, z\sb {\nu+1})$; if $b$ is absent, the star triangle inequality applies.
- Completeness: $b$ and every $x\sb n$ are isolated, so every non-eventually-constant Cauchy sequence converges to $a$.
- Kannan condition: holds for all nine constructor pair combinations.

### 3.4 Non-Metrizability of 3-g.B.m.s. and $\nu$-g.B.m.s. (Open Problem 6, Part 1)

**Theorem (`nu_gbms_non_unique_limits`, `nu_gbms_not_metrizable`, `three_gbms_not_metrizable`):** For every $\nu \ge 2$ (and in particular $\nu = 3$), let $X = \mathbb{N}$ with $d(x, x) = 0$, $d(0, n) = d(1, n) = 1/n$ for $n \ge 2$, and $d(x, y) = 1$ otherwise.
- For any $(\nu + 2)$-tuple of distinct points, pigeonhole on the three points $\{x\sb 0, x\sb 1, x\sb 2\}$ against the partition $\{0, 1\} \sqcup \{2, 3, \dots\}$ guarantees at least one non-endpoint pair of distance $1 \ge d(x\sb 0, x\sb {\nu+1})$, so $(\mathbb{N}, d)$ is a $\nu$-g.B.m.s.
- The sequence $a\sb n = n + 2$ satisfies $d(a\sb n, 0) = d(a\sb n, 1) = 1/(n + 2) \to 0$, so limits are not unique.
- Consequently, no metric $\rho$ on $\mathbb{N}$ (and no Hausdorff topology) can induce the same convergent sequences.

## 4. Formal Verification and Axiom Audit

- **Lean 4 Version:** `v4.36.0` (`Init`-only, zero external imports).
- **File:** `GeneralizedBranciariMetrics.lean` (2,822 lines).
- **Compilation:** Exit code 0, zero errors, zero warnings.
- **Axioms verified via `#print axioms`:**
  - `GenBranciari.unique_limit_of_cauchy_distinct`: `[propext, Classical.choice, Quot.sound]`
  - `GenBranciari.banach_fixed_point_nu_gbms`: `[propext, Classical.choice, Quot.sound]`
  - `GenBranciari.kannan_fixed_point_nu_gbms`: `[propext, Classical.choice, Quot.sound]`
  - `GenBranciari.kannan_counterexample_nu_gbms`: `[propext, Classical.choice, Quot.sound]`
  - `GenBranciari.nu_gbms_non_unique_limits`: `[propext, Classical.choice, Quot.sound]`
  - `GenBranciari.nu_gbms_not_metrizable`: `[propext, Classical.choice, Quot.sound]`
  - `GenBranciari.three_gbms_not_metrizable`: `[propext, Classical.choice, Quot.sound]`
- **Independent Python Verification:** `verify_all.py` passes with exit code 0, exhaustively verifying exact rational arithmetic counterexamples across $\nu \in \{2, 3, 4, 5, 6\}$ and auditing file hygiene.

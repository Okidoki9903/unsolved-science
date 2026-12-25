# [ARXM-30032] Solution: Unconditional Proof of Problem 6 / Moscariello-Sammartano Conjecture 5.3 (Strict Asymptotic Type Gap)

## 1. Target Identification & Verbatim Primary-Source Problem Statement

- **Catalog ID:** `ARXM-30032` (`unsolvedscience.org`)
- **Primary Source:** Alessio Moscariello and Alessio Sammartano, *Open problems on relations of numerical semigroups*, `arXiv:2406.00790v3` (updated 28 September 2026, downloaded to `<primary-source-archive>`), **Section 2 (Embedding dimension and multiplicity), Problem 6 (`\label{ProblemConjTem}`)**.
- **Origin Paper:** Alessio Moscariello and Alessio Sammartano, *On minimal presentations of numerical monoids*, *Bulletin of the London Mathematical Society* **57** (2025), 878–894 (`arXiv:2405.19810`, downloaded to `<primary-source-archive>`), **Section 5 (Results for the type), Conjecture 5.3**.

### Verbatim Statement (`arXiv:2406.00790v3`, lines 354–410)

> **Setup (`Section 1`, lines 181–192):**
> Let $\mathbb{N}$ denote the set of non-negative integers. A *numerical semigroup* $\Gamma \subseteq \mathbb{N}$ is a cofinite additive submonoid of $\mathbb{N}$. A numerical semigroup has a unique minimal set of generators $g_1 < g_2 < \cdots < g_e \in \Gamma$, in this case we write $\Gamma = \langle g_1, \ldots, g_e \rangle$. The number $e$ of minimal generators is called the *embedding dimension* of $\Gamma$, denoted by $\mathrm{edim}(\Gamma)$. The smallest positive integer $g_1$ belonging to $\Gamma$ is called the *multiplicity* of $\Gamma$, denoted by $\mathrm{mult}(\Gamma)$. An integer $p \in \mathbb{Z} \setminus \Gamma$ is called a *pseudo-Frobenius number* of $\Gamma$ if $p + \gamma \in \Gamma$ for all $\gamma \in \Gamma \setminus \{0\}$. The set of pseudo-Frobenius numbers of $\Gamma$ is finite, and its cardinality is called the *type* of $\Gamma$, denoted by $\mathrm{t}(\Gamma)$.
>
> **Setup (`Section 2`, lines 355–405):**
> For each $n, d \in \mathbb{N}_{>0}$, there exist unique integers $n_d > n_{d-1} > \cdots > n_j \ge j \ge 1$ such that
> $$n = \binom{n_d}{d} + \binom{n_{d-1}}{d-1} + \cdots + \binom{n_j}{j}.$$
> Let $e, m \in \mathbb{N}$ be such that $3 \le e < m$, let $r$ be the integer such that $\binom{e+r-1}{r-1} \le m < \binom{e+r}{r}$, and let $s = m - \binom{e+r-1}{r-1}$.
> Define
> $$\mathscr{T}(e, m) = \sup \big\{ \mathrm{t}(\Gamma) \mid \mathrm{edim}(\Gamma) = e + 1,\; \mathrm{mult}(\Gamma) = m \big\},$$
> $$n_{\langle d \rangle} = \binom{n_d - 1}{d} + \binom{n_{d-1} - 1}{d-1} + \cdots + \binom{n_j - 1}{j} \qquad (\text{with } 0_{\langle d \rangle} = 0),$$
> $$\mathscr{D}(e, m) = \binom{e + r - 2}{r - 1} + s_{\langle r \rangle}.$$
>
> **Problem 6 (`[MoscarielloSammartano, Conjecture 5.3]`, lines 407–410):**
> *For each fixed value of $e \ge 3$, we have $\mathscr{T}(e, m) < \mathscr{D}(e, m)$ for all $m \gg 0$.*

### Verbatim Cross-Check Against `arXiv:2405.19810` (`BLMS` 2025, lines 1216–1218)

> **Conjecture 5.3:** *For any fixed value of $e \ge 3$, we have $\mathscr{T}(e, m) < \mathscr{D}(e, m)$ for $m \gg 0$.*

**Quantifier & Convention Remarks:**
1. Notice the index convention: $\mathrm{edim}(\Gamma) = e + 1$ (so $\Gamma$ has $e$ minimal generators strictly larger than its multiplicity $m = \mathrm{mult}(\Gamma)$). Both `arXiv:2406.00790v3` and `arXiv:2405.19810` use this identical convention.
2. For every $1 \le e < m$, the numerical semigroup $\Gamma = \langle m, m+1, \dots, m+e \rangle$ has $\gcd(m, m+1) = 1$ (hence is cofinite in $\mathbb{N}$) and $m < m+1 < \cdots < m+e < 2m$ (hence all $e+1$ elements are minimal generators), so the set in the supremum defining $\mathscr{T}(e, m)$ is nonempty. Since $\mathrm{t}(\Gamma) \in \mathbb{N}$ and $\mathrm{t}(\Gamma) \le m - 1$, the supremum is a maximum.
3. For any numerical semigroup $\Gamma \ne \mathbb{N}$ (automatic whenever $\mathrm{edim}(\Gamma) = e + 1 \ge 2$), every $p \in \mathbb{Z} \setminus \Gamma$ satisfying $p + \gamma \in \Gamma$ for all $\gamma \in \Gamma \setminus \{0\}$ automatically satisfies $p > 0$: if $p < 0$, then $p + m < m$ and $p + m \in \Gamma$ forces $p + m = 0$, i.e., $p = -m$, whence $p + g_1 = g_1 - m \in \Gamma$, contradicting minimality of the generator $g_1 > m$; and $0 \in \Gamma$, so $p \ne 0$. Hence the $\mathbb{Z} \setminus \Gamma$ (`2406.00790v3`) and $\mathbb{N} \setminus \Gamma$ (`2405.19810`) definitions of pseudo-Frobenius numbers agree identically.

---

## 3. Complete, Self-Contained Proof

### Main Theorem

Let $e \ge 2$ be an integer, and define the explicit constants
$$c_e := \left(\frac{2^e}{\binom{2e}{e}}\right)^{1/e} \in (0, 1), \qquad \delta_e := (1 - c_e)^e \in (0, 1),$$
$$\theta_e := (1 - \delta_e)^{(e-1)/e} + (1 + \delta_e)^{(e-1)/e} - 1.$$

1. **(Strict asymptotic constant-factor gap):** We have $\theta_e \le 1 - \frac{e-1}{e^2} \delta_e^2 < 1$, and
   $$\limsup_{m \to \infty} \frac{\mathscr{T}(e, m)}{\mathscr{D}(e, m)} \le \theta_e < 1.$$
2. **(Explicit effective threshold):** Setting
   $$R_0(e) := \left\lfloor \frac{36 e^2 (3e + 2)}{(1 - c_e)^{2e}} \right\rfloor + 1,$$
   for every integer $m \ge \binom{e + R_0(e)}{e}$ and every numerical semigroup $\Gamma$ with $\mathrm{edim}(\Gamma) = e + 1$ and $\mathrm{mult}(\Gamma) = m$, we have
   $$\mathrm{t}(\Gamma) < \mathscr{D}(e, m).$$
   Consequently, $\mathscr{T}(e, m) < \mathscr{D}(e, m)$ for all $m \ge \binom{e + R_0(e)}{e}$.

In particular, for every fixed $e \ge 3$, $\mathscr{T}(e, m) < \mathscr{D}(e, m)$ holds for all $m \gg 0$, unconditionally resolving **Problem 6 of `ARXM-30032` (`arXiv:2406.00790v3`) / Conjecture 5.3 of Moscariello–Sammartano (*Bull. Lond. Math. Soc.* 57 (2025))**.

### Proof Overview (Why This Circumvents the Commutative-Algebra Obstruction)

Moscariello and Sammartano (`[MS25]`, Remark 2.11 and Section 5) observed that passing to the associated graded ideal $\overline{I}_\Gamma^*$ and forcing a single low-degree relation does not force strict inequality on the last Betti number $\beta_{e-1}^S(\overline{I}_\Gamma^*)$ (for example, $I = (x_1^2) + \mathfrak{m}^4 \subseteq \Bbbk[x_1, x_2, x_3]$ has colength $16$ and attains $\beta_2^S(I) = \mathscr{D}(3, 16) = 7$).

Our proof bypasses commutative algebra, Gröbner bases, Macaulay's theorem, and Valla's theorem entirely via five completely elementary steps:
1. **Lex-minimal Apéry order ideal (Lemma 1):** Map $\mathrm{Ap}(\Gamma, m)$ to the set $A \subseteq \mathbb{N}^e$ of lexicographically minimal factorizations in the non-multiplicity generators $g_1, \dots, g_e$. Then $A$ is a finite order ideal of cardinality $m$ that packs the lattice $L = \{v \in \mathbb{Z}^e : \sum_{i=1}^e v_i g_i \equiv 0 \pmod m\}$ of index $m$, and $\mathrm{t}(\Gamma) \le |\mathrm{Max}(A)|$.
2. **Exact double-counting shadow bound (Lemma 2):** A 3-line weighted double count on $A_d \times \{1, \dots, e\}$ gives $|\partial(A_d)| \ge \frac{d}{e+d-1}|A_d|$, which telescopes to $|\mathrm{Max}(A)| \le 1 + \sum_{d \ge 1} \frac{e-1}{e+d-1} |A_d|$.
3. **Finite pigeonhole on the signed difference box $Q_N$ (Lemma 3):** Counting $Q_N = \{z \in \mathbb{Z}^e : \|z^+\|_1 \le N,\; \|z^-\|_1 \le N\}$ explicitly yields $|Q_N| \ge \frac{\binom{2e}{e}}{e!} (N - e + 1)^e$. For $N \approx (e!\,m / \binom{2e}{e})^{1/e}$, pigeonhole gives $v \in L \setminus \{0\}$ with $\max(\|v^+\|_1, \|v^-\|_1) \le 2N \approx c_e (e!\,m)^{1/e}$ where $c_e = (2^e / \binom{2e}{e})^{1/e} < 1$ for all $e \ge 2$.
4. **Injection exclusion inside the simplex $\Delta_R$ (Lemma 4):** Sliding along $v$ defines an injection $A \cap \Delta_R \hookrightarrow \Delta_R \setminus T$, forcing $A$ to omit at least $\Delta_{\mathrm{miss}} = \binom{e + R - M}{e} \approx (1 - c_e)^e m$ points from $\Delta_R$.
5. **Discrete rearrangement & strict concavity (Lemma 5 & Proof of Main Theorem):** Pushing a positive fraction $\delta_e = (1 - c_e)^e$ of the mass of $A$ out of $\Delta_R$ into degrees $> R$ strictly lowers the weighted sum $1 + \sum_{d \ge 1} \frac{e-1}{e+d-1} h_d$ by a constant factor $\theta_e = (1-\delta_e)^{(e-1)/e} + (1+\delta_e)^{(e-1)/e} - 1 < 1$, which overwhelms the $O_e(1/R)$ discretization terms for all $R \ge R_0(e)$.

---

### Detailed Lemmas and Proofs

Throughout, let $\mathbf{e}_1, \dots, \mathbf{e}_e$ denote the standard basis of $\mathbb{Z}^e$. For $\alpha = (\alpha_1, \dots, \alpha_e) \in \mathbb{N}^e$, write $|\alpha|_1 := \sum_{i=1}^e \alpha_i$. For $z \in \mathbb{Z}^e$, write $z^+_i := \max(z_i, 0)$, $z^-_i := \max(-z_i, 0)$, $\|z^+\|_1 := \sum_{i=1}^e z^+_i$, and $\|z^-\|_1 := \sum_{i=1}^e z^-_i$, so $z = z^+ - z^-$. For $k \in \mathbb{N}$, define the discrete $e$-simplex
$$\Delta_k := \{ \alpha \in \mathbb{N}^e : |\alpha|_1 \le k \}, \qquad |\Delta_k| = \binom{e + k}{e},$$
and its $d$-th layer $\Delta_{k, d} := \{\alpha \in \mathbb{N}^e : |\alpha|_1 = d\}$ of cardinality $c_d := \binom{e + d - 1}{d}$.

---

#### Lemma 1 (Reduction to a Lattice-Packing Order Ideal)

Let $e \ge 2$ and $m > e$, and let $\Gamma = \langle m, g_1, \dots, g_e \rangle \subseteq \mathbb{N}$ be a numerical semigroup with $\mathrm{mult}(\Gamma) = m < g_1 < \cdots < g_e$ and $\mathrm{edim}(\Gamma) = e + 1$. Set
$$L := \left\{ v \in \mathbb{Z}^e : \sum_{i=1}^e v_i g_i \equiv 0 \pmod m \right\} \subseteq \mathbb{Z}^e.$$
Then there exists a finite nonempty subset $A \subseteq \mathbb{N}^e$ satisfying:
1. $|A| = m$ and $\mathbf{0} \in A$;
2. $A$ is an *order ideal* (down-set) in $(\mathbb{N}^e, \le_{\mathrm{comp}})$: if $\alpha \in A$ and $\beta \in \mathbb{N}^e$ satisfies $\beta_i \le \alpha_i$ for all $1 \le i \le e$, then $\beta \in A$;
3. $[\mathbb{Z}^e : L] = m$ and $(A - A) \cap L = \{\mathbf{0}\}$;
4. $\mathrm{t}(\Gamma) \le |\mathrm{Max}(A)|$, where $\mathrm{Max}(A) := \{ \alpha \in A : \alpha + \mathbf{e}_i \notin A \text{ for all } 1 \le i \le e \}$.

*Proof.*
Consider the Apéry set $\mathrm{Ap}(\Gamma, m) := \{ w \in \Gamma : w - m \notin \Gamma \}$. Since $\Gamma$ is cofinite in $\mathbb{N}$, every residue class in $\mathbb{Z}/m\mathbb{Z}$ intersects $\Gamma$, hence contains a unique smallest element of $\Gamma$, and an element $w \in \Gamma$ belongs to $\mathrm{Ap}(\Gamma, m)$ if and only if it is the least element of $\Gamma$ in its residue class modulo $m$. Thus $|\mathrm{Ap}(\Gamma, m)| = m$, $0 \in \mathrm{Ap}(\Gamma, m)$, and distinct elements of $\mathrm{Ap}(\Gamma, m)$ are incongruent modulo $m$.

For each $w \in \mathrm{Ap}(\Gamma, m)$, write $\mathbf{g} := (g_1, \dots, g_e)$ and define $F(w) := \{ \alpha \in \mathbb{N}^e : \alpha \cdot \mathbf{g} = w \}$. Writing $w = a_0 m + \sum_{i=1}^e a_i g_i$ ($a_i \in \mathbb{N}$), we must have $a_0 = 0$ (otherwise $w - m \in \Gamma$), so $F(w) \ne \emptyset$. Since the lexicographic order $<_{\mathrm{lex}}$ well-orders $\mathbb{N}^e$, $F(w)$ has a unique $<_{\mathrm{lex}}$-minimum element $u(w) \in \mathbb{N}^e$. Define
$$A := \{ u(w) : w \in \mathrm{Ap}(\Gamma, m) \} \subseteq \mathbb{N}^e.$$

1. Since $u(w) \cdot \mathbf{g} = w$, the map $w \mapsto u(w)$ is injective, so $|A| = |\mathrm{Ap}(\Gamma, m)| = m$. Also $u(0) = \mathbf{0} \in A$.
2. Let $\alpha = u(w) \in A$ with $w \in \mathrm{Ap}(\Gamma, m)$, and let $\beta \in \mathbb{N}^e$ satisfy $\beta_i \le \alpha_i$ for all $i$. Set $\gamma := \alpha - \beta \in \mathbb{N}^e$ and $w' := \beta \cdot \mathbf{g} \in \Gamma$.
   - If $w' - m \in \Gamma$, then $w - m = (w' - m) + \gamma \cdot \mathbf{g} \in \Gamma$, contradicting $w \in \mathrm{Ap}(\Gamma, m)$. Hence $w' \in \mathrm{Ap}(\Gamma, m)$.
   - If some $\beta' \in F(w')$ satisfied $\beta' <_{\mathrm{lex}} \beta$, then by translation-invariance of $<_{\mathrm{lex}}$ on $\mathbb{N}^e$, the vector $\alpha' := \beta' + \gamma \in \mathbb{N}^e$ would satisfy $\alpha' \cdot \mathbf{g} = w' + \gamma \cdot \mathbf{g} = w$ and $\alpha' <_{\mathrm{lex}} \beta + \gamma = \alpha$, contradicting $\alpha = u(w)$.
   Hence $\beta = u(w') \in A$, proving $A$ is an order ideal.
3. Because $\Gamma$ is cofinite in $\mathbb{N}$, $\gcd(m, g_1, \dots, g_e) = 1$, so by Bézout's identity there exist $c_0, c_1, \dots, c_e \in \mathbb{Z}$ with $c_0 m + \sum_{i=1}^e c_i g_i = 1$. Hence the group homomorphism $\phi : \mathbb{Z}^e \to \mathbb{Z}/m\mathbb{Z}$, $\phi(v) := \sum_{i=1}^e v_i g_i \bmod m$, is surjective with kernel $L$, giving $[\mathbb{Z}^e : L] = m$. If $\alpha, \beta \in A$ satisfy $\alpha - \beta \in L$, then $\alpha \cdot \mathbf{g} \equiv \beta \cdot \mathbf{g} \pmod m$; since both $\alpha \cdot \mathbf{g}$ and $\beta \cdot \mathbf{g}$ lie in $\mathrm{Ap}(\Gamma, m)$, we get $\alpha \cdot \mathbf{g} = \beta \cdot \mathbf{g}$, hence $\alpha = u(\alpha \cdot \mathbf{g}) = u(\beta \cdot \mathbf{g}) = \beta$. Thus $(A - A) \cap L = \{\mathbf{0}\}$.
4. Let $p \in \mathrm{PF}(\Gamma)$. Since $p \notin \Gamma$ and $m \in \Gamma \setminus \{0\}$, we have $w := p + m \in \Gamma$ and $w - m = p \notin \Gamma$, so $w \in \mathrm{Ap}(\Gamma, m)$. Put $\alpha := u(w) \in A$. For each $i \in \{1, \dots, e\}$, since $g_i \in \Gamma \setminus \{0\}$ and $p \in \mathrm{PF}(\Gamma)$, we have $(w + g_i) - m = p + g_i \in \Gamma$, hence $w + g_i \notin \mathrm{Ap}(\Gamma, m)$. If $\alpha + \mathbf{e}_i$ belonged to $A$, then $(\alpha + \mathbf{e}_i)\cdot \mathbf{g} = w + g_i$ would lie in $\mathrm{Ap}(\Gamma, m)$, a contradiction. Therefore $\alpha \in \mathrm{Max}(A)$. The map $p \mapsto u(p + m)$ from $\mathrm{PF}(\Gamma)$ to $\mathrm{Max}(A)$ is injective (since $p = u(p+m)\cdot \mathbf{g} - m$), whence $\mathrm{t}(\Gamma) = |\mathrm{PF}(\Gamma)| \le |\mathrm{Max}(A)|$. $\blacksquare$

---

#### Lemma 2 (Double-Counting Lower-Shadow and Weighted-Sum Bound)

Let $e \ge 2$, and let $A \subseteq \mathbb{N}^e$ be any finite nonempty order ideal. For each $d \in \mathbb{N}$, let $A_d := \{\alpha \in A : |\alpha|_1 = d\}$ and $h_d := |A_d|$. Then $h_0 = 1$, $0 \le h_d \le c_d = \binom{e + d - 1}{d}$ for all $d \ge 0$, and
$$|\mathrm{Max}(A)| \le 1 + \sum_{d=1}^\infty \frac{e - 1}{e + d - 1} h_d.$$

*Proof.*
Since $A$ is nonempty and downward-closed, $\mathbf{0} \in A$, so $h_0 = 1$. Clearly $A_d \subseteq \Delta_{d, d}$ gives $0 \le h_d \le \binom{e + d - 1}{d}$.
For $d \ge 1$, define the lower shadow
$$\partial(A_d) := \{ \alpha - \mathbf{e}_j : \alpha \in A_d,\; j \in \{1, \dots, e\},\; \alpha_j \ge 1 \}.$$
Every $\beta = \alpha - \mathbf{e}_j \in \partial(A_{d+1})$ ($d \ge 0$) satisfies $\beta \le_{\mathrm{comp}} \alpha \in A$ (so $\beta \in A_d$) and $\beta + \mathbf{e}_j = \alpha \in A$ (so $\beta \notin \mathrm{Max}(A)$). Hence $\partial(A_{d+1}) \subseteq A_d \setminus \mathrm{Max}(A)$, which yields
$$|A_d \cap \mathrm{Max}(A)| \le h_d - |\partial(A_{d+1})| \qquad \text{for all } d \ge 0.$$

Next, for any $d \ge 1$, the map $(\alpha, j) \mapsto (\alpha - \mathbf{e}_j, j)$ is a bijection between
$$\{ (\alpha, j) \in A_d \times \{1, \dots, e\} : \alpha_j \ge 1 \} \quad \text{and} \quad \{ (\beta, j) \in \partial(A_d) \times \{1, \dots, e\} : \beta + \mathbf{e}_j \in A_d \},$$
with inverse $(\beta, j) \mapsto (\beta + \mathbf{e}_j, j)$ and coordinate relation $\alpha_j = \beta_j + 1$. Since $|\beta|_1 = d - 1$ for every $\beta \in \partial(A_d)$, double counting yields
$$d \, h_d = \sum_{\alpha \in A_d} \sum_{\substack{j=1 \\ \alpha_j \ge 1}}^e \alpha_j = \sum_{\beta \in \partial(A_d)} \sum_{\substack{j=1 \\ \beta + \mathbf{e}_j \in A_d}}^e (\beta_j + 1) \le \sum_{\beta \in \partial(A_d)} \sum_{j=1}^e (\beta_j + 1) = (e + d - 1) |\partial(A_d)|.$$
Thus $|\partial(A_d)| \ge \frac{d}{e + d - 1} h_d$ for all $d \ge 1$. Letting $D := \max\{|\alpha|_1 : \alpha \in A\}$ (so $h_{D+1} = 0$) and summing over $d = 0, 1, \dots, D$:
$$|\mathrm{Max}(A)| = \sum_{d=0}^D |A_d \cap \mathrm{Max}(A)| \le \sum_{d=0}^D \left(h_d - \frac{d + 1}{e + d} h_{d+1}\right) = h_0 + \sum_{d=1}^D \left(1 - \frac{d}{e + d - 1}\right) h_d = 1 + \sum_{d=1}^D \frac{e - 1}{e + d - 1} h_d. \quad \blacksquare$$

---

#### Lemma 3 (Discrete Signed-Box Counting and Short Lattice Vector)

Let $e \ge 2$, $m \ge 1$, and let $L \subseteq \mathbb{Z}^e$ be a subgroup of index $[\mathbb{Z}^e : L] = m$. For each integer $N \ge 1$, define
$$Q_N := \{ z \in \mathbb{Z}^e : \|z^+\|_1 \le N \text{ and } \|z^-\|_1 \le N \}.$$
Then:
1. For all $N \ge 1$,
   $$|Q_N| = \sum_{k=0}^e \binom{e}{k} \binom{N}{k} \binom{N + e - k}{e - k}.$$
2. For all $N \ge e$,
   $$|Q_N| \ge \frac{\binom{2e}{e}}{e!} (N - e + 1)^e.$$
3. Letting $c_e := \left(2^e / \binom{2e}{e}\right)^{1/e}$, we have $c_e \le (2/3)^{(e-1)/e} < 1$, and there exists a nonzero vector $v \in L \setminus \{\mathbf{0}\}$ such that $M := \max(\|v^+\|_1, \|v^-\|_1)$ satisfies
   $$1 \le M \le c_e (e!\, m)^{1/e} + 2e.$$

*Proof.*
1. Partition $Q_N$ according to the subset $S(z) := \{ i \in \{1, \dots, e\} : z_i > 0 \}$. For a fixed $S \subseteq \{1, \dots, e\}$ of cardinality $k$:
   - The tuple $(z_i)_{i \in S}$ consists of $k$ positive integers with sum at most $N$. Setting $y_i := z_i - 1 \ge 0$, these are in bijection with tuples in $\mathbb{N}^k$ of sum at most $N - k$, of which there are $\binom{(N - k) + k}{k} = \binom{N}{k}$ (equally valid when $k > N$, where both sides are $0$, and when $k = 0$, where both sides are $1$).
   - Independently, the tuple $(-z_i)_{i \notin S}$ consists of $e - k$ non-negative integers with sum at most $N$, of which there are $\binom{N + e - k}{e - k}$.
   Summing over all $\binom{e}{k}$ subsets $S$ of size $k$ ($0 \le k \le e$) yields (1).

2. Assume $N \ge e$. For each $k \in \{0, \dots, e\}$:
   - In $\binom{N}{k} = \frac{1}{k!} \prod_{i=0}^{k-1} (N - i)$, every factor satisfies $N - i \ge N - k + 1 \ge N - e + 1 \ge 1$.
   - In $\binom{N + e - k}{e - k} = \frac{1}{(e-k)!} \prod_{j=1}^{e-k} (N + j)$, every factor satisfies $N + j \ge N + 1 \ge N - e + 1$.
   Hence $\binom{N}{k} \binom{N + e - k}{e - k} \ge \frac{(N - e + 1)^e}{k!(e - k)!}$. Multiplying by $\binom{e}{k}$ and summing over $k = 0, \dots, e$, using Vandermonde's identity $\sum_{k=0}^e \binom{e}{k}^2 = \binom{2e}{e}$:
   $$|Q_N| \ge \sum_{k=0}^e \binom{e}{k} \frac{(N - e + 1)^e}{k!(e - k)!} = \frac{(N - e + 1)^e}{e!} \sum_{k=0}^e \binom{e}{k}^2 = \frac{\binom{2e}{e}}{e!} (N - e + 1)^e.$$

3. First observe the identity $\binom{2e}{e} = \frac{(2e)!}{(e!)^2} = 2^e \prod_{j=1}^e \frac{2j - 1}{j}$, so for $e \ge 2$,
   $$c_e^e = \frac{2^e}{\binom{2e}{e}} = \prod_{j=2}^e \frac{j}{2j - 1} \le \left(\frac{2}{3}\right)^{e - 1} < 1,$$
   since $\frac{j}{2j - 1} \le \frac{2}{3} \iff 3j \le 4j - 2 \iff j \ge 2$. Taking $e$-th roots gives $c_e \le (2/3)^{(e-1)/e} < 1$.

   Now choose the integer
   $$N := \left\lfloor \left(\frac{e!\, m}{\binom{2e}{e}}\right)^{1/e} \right\rfloor + e.$$
   Then $N \ge e$ and $N - e + 1 > \left(e!\, m / \binom{2e}{e}\right)^{1/e}$, so part (2) gives $|Q_N| > m = [\mathbb{Z}^e : L]$. By the pigeonhole principle applied to the quotient map $Q_N \to \mathbb{Z}^e / L$, there exist distinct $z^{(1)}, z^{(2)} \in Q_N$ with $v := z^{(1)} - z^{(2)} \in L \setminus \{\mathbf{0}\}$. For any $a, b \in \mathbb{Z}$, we have $(a - b)^+ = \max(a - b, 0) \le \max(a, 0) + \max(-b, 0) = a^+ + b^-$ and $(a - b)^- = (b - a)^+ \le b^+ + a^-$. Summing over $i = 1, \dots, e$ yields
   $$\|v^+\|_1 \le \|(z^{(1)})^+\|_1 + \|(z^{(2)})^-\|_1 \le 2N, \qquad \|v^-\|_1 \le \|(z^{(1)})^-\|_1 + \|(z^{(2)})^+\|_1 \le 2N.$$
   Since $v \ne \mathbf{0}$, $M = \max(\|v^+\|_1, \|v^-\|_1) \ge 1$, and
   $$M \le 2N \le 2 \left(\frac{e!\, m}{\binom{2e}{e}}\right)^{1/e} + 2e = c_e (e!\, m)^{1/e} + 2e. \quad \blacksquare$$

---

#### Lemma 4 (Injection Exclusion Inside $\Delta_R$)

Let $e \ge 2$, let $L \subseteq \mathbb{Z}^e$ be a subgroup, let $A \subseteq \mathbb{N}^e$ satisfy $(A - A) \cap L = \{\mathbf{0}\}$, and let $v \in L \setminus \{\mathbf{0}\}$ have $M := \max(\|v^+\|_1, \|v^-\|_1)$. Then for every integer $R \ge M$,
$$|A \cap \Delta_R| \le |\Delta_R| - |\Delta_{R - M}| = \binom{e + R}{e} - \binom{e + R - M}{e}.$$

*Proof.*
Define $T := \{ \alpha \in \Delta_R : \alpha + v \in \Delta_R \}$ and $U := \Delta_R \setminus T = \{ \alpha \in \Delta_R : \alpha + v \notin \Delta_R \}$.

First, for every $u \in \Delta_{R - M}$, set $\alpha := u + v^- \in \mathbb{N}^e$. Then $|\alpha|_1 = |u|_1 + \|v^-\|_1 \le (R - M) + M = R$, so $\alpha \in \Delta_R$, and $\alpha + v = u + v^+ \in \mathbb{N}^e$ satisfies $|\alpha + v|_1 = |u|_1 + \|v^+\|_1 \le (R - M) + M = R$, so $\alpha + v \in \Delta_R$. Thus $u \mapsto u + v^-$ injects $\Delta_{R - M}$ into $T$, whence $|T| \ge |\Delta_{R - M}| = \binom{e + R - M}{e}$.

Second, define a map $\psi : A \cap \Delta_R \to U$ as follows. For any $\alpha \in A \cap \Delta_R$, since $\Delta_R$ is finite and $v \ne \mathbf{0}$, the set $\{k \in \mathbb{N} : \alpha + k v \in \Delta_R\}$ is finite and nonempty (containing $0$); let $k(\alpha)$ be its maximum, and set $\psi(\alpha) := \alpha + k(\alpha) v$. By maximality of $k(\alpha)$, we have $\psi(\alpha) \in \Delta_R$ and $\psi(\alpha) + v \notin \Delta_R$, so $\psi(\alpha) \in U$. Moreover, $\psi$ is injective: if $\psi(\alpha) = \psi(\beta)$ for $\alpha, \beta \in A \cap \Delta_R$, then
$$\alpha - \beta = \big(k(\beta) - k(\alpha)\big) v \in (A - A) \cap L = \{\mathbf{0}\},$$
so $\alpha = \beta$. Therefore $|A \cap \Delta_R| \le |U| = |\Delta_R| - |T| \le \binom{e + R}{e} - \binom{e + R - M}{e}$. $\blacksquare$

---

#### Lemma 5 (Exact Discrete Rearrangement — Master Corollary)

Let $e \ge 2$, let $A \subseteq \mathbb{N}^e$ be a finite nonempty order ideal of cardinality $|A| = m$, and let $R \in \mathbb{N}$. Suppose $\Delta' \in \mathbb{R}$ satisfies
$$|A \cap \Delta_R| \le |\Delta_R| - \Delta'.$$
Then for any integers $a, b$ satisfying $0 \le a \le R \le b$, $|\Delta_a| \ge |\Delta_R| - \Delta'$, and $|\Delta_b| \ge m + \Delta'$, we have
$$|\mathrm{Max}(A)| \le \binom{e + a - 1}{e - 1} + \binom{e + b - 1}{e - 1} - \binom{e + R - 1}{e - 1}.$$

*Proof.*
Set $w_d := \frac{e - 1}{e + d - 1}$ for $d \in \mathbb{N}$ (so $w_0 = 1$ and $w_0 > w_1 > w_2 > \cdots > 0$), $h_d := |A_d|$, and $H_R := \sum_{d=0}^R h_d = |A \cap \Delta_R|$. Note that $c_d = \binom{e + d - 1}{d}$ satisfies $\sum_{d=0}^k c_d = |\Delta_k| = \binom{e + k}{e}$ and the exact telescoping identity
$$\sum_{d=0}^k w_d c_d = 1 + \sum_{d=1}^k \frac{e - 1}{e + d - 1} \binom{e + d - 1}{d} = 1 + \sum_{d=1}^k \binom{e + d - 2}{e - 2} = 1 + \sum_{d=1}^k \left(\binom{e + d - 1}{e - 1} - \binom{e + d - 2}{e - 1}\right) = \binom{e + k - 1}{e - 1}$$
for every $k \in \mathbb{N}$ (using $\binom{e - 1}{e - 1} = 1$ and Pascal's identity $\binom{e + d - 2}{e - 2} = \binom{e + d - 1}{e - 1} - \binom{e + d - 2}{e - 1}$ for $d \ge 1$).

Now split the weighted sum from Lemma 2 at $R$:
1. **Degrees $0 \le d \le R$:** For $0 \le d \le a$ we have $h_d - c_d \le 0$ and $w_d \ge w_a$, so $w_d(h_d - c_d) \le w_a(h_d - c_d)$. For $a + 1 \le d \le R$ we have $h_d \ge 0$ and $w_d \le w_a$, so $w_d h_d \le w_a h_d$. Summing gives
   $$\sum_{d=0}^R w_d h_d - \sum_{d=0}^a w_d c_d = \sum_{d=0}^a w_d(h_d - c_d) + \sum_{d=a+1}^R w_d h_d \le w_a \left(\sum_{d=0}^a (h_d - c_d) + \sum_{d=a+1}^R h_d\right) = w_a \big(H_R - |\Delta_a|\big).$$
2. **Degrees $d \ge R + 1$:** For $R + 1 \le d \le b$ we have $h_d - c_d \le 0$ and $w_d \ge w_b$, so $w_d(h_d - c_d) \le w_b(h_d - c_d)$. For $d \ge b + 1$ we have $h_d \ge 0$ and $w_d \le w_b$, so $w_d h_d \le w_b h_d$. Since $\sum_{d=R+1}^\infty h_d = m - H_R$ and $\sum_{d=R+1}^b c_d = |\Delta_b| - |\Delta_R|$, summing gives
   $$\sum_{d=R+1}^\infty w_d h_d - \sum_{d=R+1}^b w_d c_d \le w_b \big(m - H_R - |\Delta_b| + |\Delta_R|\big).$$

Adding (1) and (2), applying Lemma 2 and the telescoping identity $\sum_{d=0}^k w_d c_d = \binom{e+k-1}{e-1}$:
$$|\mathrm{Max}(A)| \le \binom{e + a - 1}{e - 1} + \binom{e + b - 1}{e - 1} - \binom{e + R - 1}{e - 1} + (w_a - w_b) H_R - w_a |\Delta_a| + w_b \big(m + |\Delta_R| - |\Delta_b|\big).$$
Because $a \le b$ implies $w_a - w_b \ge 0$, substituting $H_R \le |\Delta_R| - \Delta'$ yields
$$|\mathrm{Max}(A)| \le \binom{e + a - 1}{e - 1} + \binom{e + b - 1}{e - 1} - \binom{e + R - 1}{e - 1} + w_a \big(|\Delta_R| - \Delta' - |\Delta_a|\big) + w_b \big(m + \Delta' - |\Delta_b|\big).$$
Since $w_a, w_b > 0$, $|\Delta_R| - \Delta' - |\Delta_a| \le 0$, and $m + \Delta' - |\Delta_b| \le 0$, the last two terms are non-positive and drop out. $\blacksquare$

---

#### Lemma 6 (Elementary Concavity Gap)

For every integer $e \ge 2$ and every real $\delta \in (0, 1)$,
$$(1 - \delta)^{(e-1)/e} + (1 + \delta)^{(e-1)/e} \le 2 - \frac{e - 1}{e^2} \delta^2.$$

*Proof.*
Let $f(t) := t^{(e-1)/e}$ for $t > 0$. Then $f'(t) = \frac{e-1}{e} t^{-1/e}$ and $f''(t) = -\frac{e-1}{e^2} t^{-1 - 1/e}$. By the Fundamental Theorem of Calculus applied twice on $[1 - \delta, 1 + \delta] \subset (0, 2)$:
$$f(1 + \delta) + f(1 - \delta) - 2 f(1) = \int_0^\delta \big(f'(1 + u) - f'(1 - u)\big)\, du = \int_0^\delta \int_0^u \big(f''(1 + w) + f''(1 - w)\big)\, dw\, du.$$
For every $w \in [0, \delta] \subset [0, 1)$, AM–GM gives
$$(1 + w)^{-1 - 1/e} + (1 - w)^{-1 - 1/e} \ge 2 \big((1 + w)(1 - w)\big)^{-(1 + 1/e)/2} = 2 (1 - w^2)^{-(1 + 1/e)/2} \ge 2,$$
whence $f''(1 + w) + f''(1 - w) \le -\frac{2(e - 1)}{e^2}$. Integrating over $0 \le w \le u \le \delta$ yields
$$f(1 + \delta) + f(1 - \delta) - 2 \le -\frac{2(e - 1)}{e^2} \int_0^\delta u \, du = -\frac{e - 1}{e^2} \delta^2. \quad \blacksquare$$

---

### Proof of the Main Theorem

Fix $e \ge 2$ and let $m > e$. Let $r \ge 2$ be the unique integer satisfying $\binom{e + r - 1}{r - 1} \le m < \binom{e + r}{r}$, and set $R := r - 1 \ge 1$. Then
$$|\Delta_R| = \binom{e + R}{e} \le m < \binom{e + R + 1}{e} = |\Delta_{R + 1}|,$$
and since $s = m - \binom{e + R}{e} \ge 0$ implies $s_{\langle R + 1 \rangle} \ge 0$, we have the lower bound
$$\mathscr{D}(e, m) = \binom{e + r - 2}{r - 1} + s_{\langle r \rangle} = \binom{e + R - 1}{e - 1} + s_{\langle R + 1 \rangle} \ge \binom{e + R - 1}{e - 1}. \tag{1}$$

Recall the elementary binomial inequalities valid for all integers $k \ge 0$ and $d \ge 1$:
$$\frac{k^d}{d!} \le \frac{(k + 1)^d}{d!} \le \binom{d + k}{d} = \frac{(k + 1)(k + 2) \cdots (k + d)}{d!} \le \frac{(k + d)^d}{d!}. \tag{2}$$

Let $\Gamma$ be any numerical semigroup with $\mathrm{edim}(\Gamma) = e + 1$ and $\mathrm{mult}(\Gamma) = m$. By Lemmas 1 and 3, there exist an order ideal $A \subseteq \mathbb{N}^e$ of size $m$ with $\mathrm{t}(\Gamma) \le |\mathrm{Max}(A)|$ and $(A - A) \cap L = \{\mathbf{0}\}$, and a nonzero $v \in L \setminus \{\mathbf{0}\}$ with $M = \max(\|v^+\|_1, \|v^-\|_1)$ satisfying
$$M \le c_e (e!\, m)^{1/e} + 2e.$$
Since $e!\, m < e!\, \binom{e + R + 1}{e} \le (R + e + 1)^e$ by (2) and $c_e < 1$ by Lemma 3(3), we obtain
$$M < c_e (R + e + 1) + 2e < c_e R + 3e + 1. \tag{3}$$

Now let $\delta \in (0, \delta_e)$ be any real number (so $\delta < (1 - c_e)^e < 1$, and $\delta^{1/e} < 1 - c_e$). Define the integers
$$a := \big\lceil (1 - \delta)^{1/e} (R + e) \big\rceil, \qquad b := \big\lceil (1 + \delta)^{1/e} (R + e + 1) \big\rceil,$$
and set $A_0 := (1 - \delta)^{1/e} \in (0, 1)$, $B_0 := (1 + \delta)^{1/e} \in (1, 2)$ (since $1 + \delta < 2$ and $e \ge 2$).

Suppose $R$ satisfies the two conditions:
$$(1 - c_e - \delta^{1/e}) R \ge 3e + 1 + \delta^{1/e} e, \tag{C1}$$
$$(1 - A_0) R \ge e + 1. \tag{C2}$$

We verify all hypotheses of Lemmas 4 and 5 with $\Delta' := \delta |\Delta_R|$:
- From (3) and (C1), $R - M > (1 - c_e) R - (3e + 1) \ge \delta^{1/e}(R + e) > 0$. In particular $R \ge M$, so Lemma 4 applies and yields $|A \cap \Delta_R| \le |\Delta_R| - \Delta_{\mathrm{miss}}$ with $\Delta_{\mathrm{miss}} = \binom{e + R - M}{e}$. By (2),
  $$e!\, \Delta_{\mathrm{miss}} \ge (R - M)^e \ge \delta (R + e)^e \ge \delta\, e!\, |\Delta_R| = e!\, \Delta',$$
  so $|A \cap \Delta_R| \le |\Delta_R| - \Delta'$.
- By definition of $a$ and (C2), $a \ge 1$ and $a < A_0(R + e) + 1 = A_0 R + A_0 e + 1 < A_0 R + e + 1 \le R$, so $0 \le a \le R$. By (2),
  $$e!\, |\Delta_a| \ge a^e \ge (1 - \delta)(R + e)^e \ge (1 - \delta)\, e!\, |\Delta_R| = e!\, (|\Delta_R| - \Delta').$$
- By definition of $b$, $b \ge R + e + 1 > R$, and by (2),
  $$e!\, |\Delta_b| \ge b^e \ge (1 + \delta)(R + e + 1)^e = (R + e + 1)^e + \delta(R + e + 1)^e \ge e!\, |\Delta_{R+1}| + \delta\, e!\, |\Delta_R| > e!\, (m + \Delta').$$

Hence Lemma 5 applies and gives
$$\mathrm{t}(\Gamma) \le |\mathrm{Max}(A)| \le \binom{e + a - 1}{e - 1} + \binom{e + b - 1}{e - 1} - \binom{e + R - 1}{e - 1}. \tag{4}$$
Moreover, using $a < A_0 R + e + 1$ and $b < B_0(R + e + 1) + 1 < B_0 R + 2(e + 1) + 1$ (since $B_0 < 2$), we have
$$a + e - 1 < A_0 R + 2e, \qquad b + e - 1 < B_0 R + 3e + 2.$$
Applying (2) with $d = e - 1$ to each binomial coefficient in (4) and dividing by $\mathscr{D}(e, m) \ge \binom{e + R - 1}{e - 1} \ge R^{e-1}/(e-1)!$ from (1), we obtain
$$\frac{\mathrm{t}(\Gamma)}{\mathscr{D}(e, m)} \le \frac{\binom{e + a - 1}{e - 1} + \binom{e + b - 1}{e - 1}}{\binom{e + R - 1}{e - 1}} - 1 \le \left(A_0 + \frac{2e}{R}\right)^{e - 1} + \left(B_0 + \frac{3e + 2}{R}\right)^{e - 1} - 1. \tag{5}$$
Because (5) holds uniformly for all numerical semigroups $\Gamma$ with $\mathrm{edim}(\Gamma) = e + 1$ and $\mathrm{mult}(\Gamma) = m$, taking the supremum over $\Gamma$ gives the same upper bound for $\mathscr{T}(e, m) / \mathscr{D}(e, m)$.

**Proof of Part 1 (Asymptotic bound):**
Fix any $\varepsilon \in (0, \delta_e)$ and set $\delta := \delta_e - \varepsilon \in (0, \delta_e)$. Since $1 - c_e - \delta^{1/e} > 0$ and $1 - A_0 > 0$, conditions (C1) and (C2) hold for all sufficiently large $R$, i.e., all sufficiently large $m$. Taking $\limsup_{m \to \infty}$ (so $R \to \infty$) in (5) yields
$$\limsup_{m \to \infty} \frac{\mathscr{T}(e, m)}{\mathscr{D}(e, m)} \le A_0^{e - 1} + B_0^{e - 1} - 1 = (1 - \delta)^{(e - 1)/e} + (1 + \delta)^{(e - 1)/e} - 1.$$
Letting $\varepsilon \downarrow 0$ and using continuity of $t \mapsto (1 - t)^{(e-1)/e} + (1 + t)^{(e-1)/e} - 1$ on $[0, \delta_e]$ gives
$$\limsup_{m \to \infty} \frac{\mathscr{T}(e, m)}{\mathscr{D}(e, m)} \le \theta_e \le 1 - \frac{e - 1}{e^2} \delta_e^2 < 1,$$
where the second inequality is Lemma 6.

**Proof of Part 2 (Explicit effective threshold):**
Set $\delta := \frac{1}{2} \delta_e = \frac{1}{2}(1 - c_e)^e \in (0, \frac{1}{2})$, and suppose $m \ge \binom{e + R_0(e)}{e}$, so that
$$R \ge R_0(e) := \left\lfloor \frac{36 e^2 (3e + 2)}{(1 - c_e)^{2e}} \right\rfloor + 1 > \frac{9 e^2 (3e + 2)}{\delta^2}. \tag{6}$$
We verify (C1), (C2), and strict inequality $< 1$ in (5):
- **Check (C1):** By Bernoulli's inequality, $(1 - \frac{1}{2e})^e \ge 1 - e \cdot \frac{1}{2e} = \frac{1}{2}$, so $2^{-1/e} \le 1 - \frac{1}{2e}$ and hence $1 - c_e - \delta^{1/e} = (1 - 2^{-1/e})(1 - c_e) \ge \frac{1 - c_e}{2e}$. Also $\delta^{1/e} < 1$ implies $3e + 1 + \delta^{1/e} e < 4e + 1$. Since $0 < 1 - c_e < 1$ and $e \ge 2$, we have $(1 - c_e)^{2e} < 1 - c_e$, so (6) gives
  $$(1 - c_e - \delta^{1/e}) R > \frac{1 - c_e}{2e} \cdot \frac{36 e^2 (3e + 2)}{1 - c_e} = 18 e(3e + 2) > 4e + 1 > 3e + 1 + \delta^{1/e} e.$$
- **Check (C2):** By Bernoulli's inequality, $(1 - \frac{\delta}{e})^e \ge 1 - \delta$, so $A_0 = (1 - \delta)^{1/e} \le 1 - \frac{\delta}{e}$, i.e., $1 - A_0 \ge \frac{\delta}{e}$. Since $\delta < \frac{1}{2}$, (6) gives
  $$(1 - A_0) R > \frac{\delta}{e} \cdot \frac{9 e^2 (3e + 2)}{\delta^2} > 18 e (3e + 2) > e + 1.$$
- **Check strictness in (5):** Put $C := \frac{3e + 2}{R}$. Since $\delta < \frac{1}{2}$, (6) implies $R > 36 e^2 (3e + 2) > e(3e + 2)$, so $C < \frac{1}{e}$. Recall the elementary algebraic identity for any $X \ge 0$, $C \ge 0$, and $n = e - 1 \ge 1$:
  $$(X + C)^{e - 1} - X^{e - 1} = C \sum_{j=0}^{e - 2} (X + C)^j X^{e - 2 - j} \le (e - 1) C (X + C)^{e - 2}.$$
  Also $(1 + \frac{1}{e})^e = \sum_{k=0}^e \binom{e}{k} e^{-k} \le 1 + 1 + \sum_{k=2}^e \frac{1}{k!} \le 2 + \sum_{k=2}^e \frac{1}{2^{k-1}} < 3$.
  - For $X = A_0 < 1$: $(A_0 + C)^{e - 2} < (1 + \frac{1}{e})^{e - 2} < 3$ (also trivially $1 < 3$ when $e = 2$).
  - For $X = B_0 = (1 + \delta)^{1/e} > 1$: $B_0 + C = B_0(1 + \frac{C}{B_0}) < B_0(1 + \frac{1}{e})$, so $(B_0 + C)^{e - 2} < B_0^{e - 2} (1 + \frac{1}{e})^{e - 2} < (1 + \delta) \cdot 3 < 6$ (also $1 < 6$ when $e = 2$).

  Since $\frac{2e}{R} < C$, inequality (5) and Lemma 6 yield
  $$\frac{\mathrm{t}(\Gamma)}{\mathscr{D}(e, m)} \le (A_0 + C)^{e - 1} + (B_0 + C)^{e - 1} - 1 < A_0^{e - 1} + B_0^{e - 1} - 1 + 9(e - 1) C \le 1 - \frac{e - 1}{e^2} \delta^2 + \frac{9(e - 1)(3e + 2)}{R}.$$
  By (6), $R > \frac{9 e^2 (3e + 2)}{\delta^2}$, so $\frac{9(e - 1)(3e + 2)}{R} < \frac{e - 1}{e^2} \delta^2$, and therefore
  $$\frac{\mathrm{t}(\Gamma)}{\mathscr{D}(e, m)} < 1, \qquad \text{i.e.,} \qquad \mathrm{t}(\Gamma) < \mathscr{D}(e, m).$$
  Taking the supremum (maximum) over all $\Gamma$ with $\mathrm{edim}(\Gamma) = e + 1$ and $\mathrm{mult}(\Gamma) = m$ completes the proof. $\blacksquare$

---

### Numerical Table of Explicit Constants (Verified by `verify.py`)

| $e$ | $\mathrm{edim}(\Gamma) = e + 1$ | $c_e = (2^e / \binom{2e}{e})^{1/e}$ | $\delta_e = (1 - c_e)^e$ | $\theta_e = \limsup$ bound | $R_0(e)$ (analytic) | $R_{\min}(e)$ (exact Master Corollary) |
|---:|---:|---:|---:|---:|---:|---:|
| $2$ | $3$ | $0.81650$ | $0.033674$ | $0.99971642$ | $1{,}015{,}959$ | $9{,}614$ |
| $3$ | $4$ | $0.73681$ | $0.018232$ | $0.99992613$ | $10{,}722{,}222$ | $47{,}432$ |
| $4$ | $5$ | $0.69144$ | $0.009065$ | $0.99998459$ | $98{,}141{,}159$ | $418{,}225$ |
| $5$ | $6$ | $0.66184$ | $0.004422$ | $0.99999687$ | $782{,}362{,}354$ | $2{,}364{,}516$ |
| $6$ | $7$ | $0.64084$ | $0.002146$ | $0.99999936$ | $5{,}626{,}214{,}867$ | — |

---

## 4. Lean 4 + Mathlib4 Formalization Blueprint

Because the entire proof avoids commutative algebra, local cohomology, Gröbner bases, Macaulay's theorem, and Lebesgue measure theory, it is exceptionally well suited for a clean, zero-`sorry` Mathlib4 formalization (~450–600 lines total):

1. **Core definitions (`NumericalSemigroup`, `AperySet`, `PseudoFrobenius`, `MacaulayD`):**
   - `structure NumericalSemigroup` (submonoid `S : AddSubmonoid ℕ` with `(Sᶜ : Set ℕ).Finite`), minimal generators (`S \ (S⁺ + S⁺)`), `edim`, `mult`, `PF`, `type`.
   - `MacaulayExpand` and `D_bound (e m : ℕ) : ℕ`, with immediate lemma `D_bound_ge_choose : Nat.choose (e + r - 2) (r - 1) ≤ D_bound e m`.
2. **Lemma 1 (`lex_order_ideal_of_semigroup`):**
   - Use `Fin e → ℕ` with `Lex (Fin e → ℕ)` (`WellFoundedLT` from Mathlib's `Pi.Lex.wellFoundedLT`).
   - Construct `u : AperySet Γ → (Fin e → ℕ)` via `WellFounded.min`, prove `A.card = m`, `IsLowerSet A`, `card (QuotientAddGroup.Quotient L) = m` (via `ZMod m` surjection from `Nat.gcd_eq_one`), `(A - A) ∩ L = {0}`, and `PF.card ≤ Max(A).card` via `Finset.card_le_card_of_injOn`.
3. **Lemma 2 (`max_card_le_weighted_sum`):**
   - Pure `Finset.sum` double-counting over `A_d : Finset (Fin e → ℕ)` and `Fin e`, using `Finset.sum_nbij'` for the bijection `(α, j) ↦ (α - single j 1, j)` and `Finset.sum_range_sub` for telescoping over `ℚ`.
4. **Lemma 3 (`card_Q_N_ge` and `exists_short_lattice_vector`):**
   - Define `Q (e N : ℕ) : Finset (Fin e → ℤ)`. Prove `card (Q e N) = ∑ k ∈ Finset.range (e+1), ...` via `Finset.card_biUnion` over `S : Finset (Fin e)` and standard stars-and-bars (`Finset.card_sym` / `Nat.choose`).
   - Prove `e! * (Q e N).card ≥ Nat.choose (2*e) e * (N - e + 1)^e` using `Nat.sum_range_choose_sq` (Vandermonde) and `Finset.prod_le_prod`.
   - Apply `Fintype.exists_ne_map_eq_of_card_lt` (pigeonhole) to `Q e N → ZMod m` to obtain `v ∈ L \ {0}` with `M ≤ 2*N`.
5. **Lemma 4 (`card_inter_simplex_le`):**
   - Define `psi (α : A ∩ Δ_R)` as `α + k(α) • v` where `k(α)` is maximal (`Nat.findGreatest`), prove `Set.InjOn psi (A ∩ Δ_R)` and `Finset.card_le_card_of_injOn` into `Δ_R \ T`, plus `Δ_{R - M}.card ≤ T.card` via `u ↦ u + v⁻`.
6. **Lemma 5 & Main Theorem (`master_corollary`, `concavity_gap`, `moscariello_sammartano_conj_5_3`):**
   - Lemma 5: pure `ℚ` / `ℝ` `Finset.sum` algebra + `Nat.choose_succ_succ` telescoping.
   - Lemma 6: `intervalIntegral` + `Real.geom_mean_le_arith_mean2_weighted` (AM–GM) — or directly via `HasDerivAt` / `ConvexOn` on `f(1+u) + f(1-u) + ((e-1)/e^2) * u^2` (even cleaner: differentiate `g(u) := (1+u)^α + (1-u)^α + α(1-α)u^2` twice; `g(0)=2`, `g'(0)=0`, and `g''(u) = α(α-1)[(1+u)^{α-2} + (1-u)^{α-2} - 2] ≤ 0` by AM–GM!! Zero integration needed in Lean 4!).
   - Combine in `theorem moscariello_sammartano_conj_5_3 (e : ℕ) (he : 3 ≤ e) : ∃ M, ∀ m ≥ M, T e m < D e m`.

*Note on Lemma 6 Lean shortcut:* Differentiating $g(u) := (1+u)^\alpha + (1-u)^\alpha + \alpha(1-\alpha) u^2$ ($\alpha = (e-1)/e$) gives $g(0)=2$, $g'(0)=0$, and $g''(u) = -\alpha(1-\alpha)\big[(1+u)^{\alpha-2} + (1-u)^{\alpha-2} - 2\big] \le 0$ by AM–GM, so `antitoneOn_of_deriv_nonpos` proves $g(\delta) \le g(0) = 2$ with zero integration!

---

## 5. Verification Log

- Standalone verifier: `verify.py` (Python 3 stdlib only; `require()` helper; zero bare `assert`; raw `r"""` docstrings).
- Executed command: `python -O -W error verify.py` -> **exit code 0** (`ALL VERIFICATION CHECKS PASSED.`).
- Covers:
  - Nonemptiness witnesses across 185 pairs $(e, m)$.
  - Lemmas 1 & 2 across 71 concrete numerical semigroups ($e = 2..5$, including `[MS25]` Proposition 5.4's $\langle 11, 12, 14, 15, 20 \rangle$).
  - Exact rational telescoping identity for $e = 2..9$, $k = 0..29$.
  - Brute-force enumeration of $Q_N$ and exact integer lower bounds in Lemma 3 ($e = 2..10$, $N = e..40$).
  - Explicit construction of $v \in L \setminus \{0\}$, injection $\psi$, Lemma 4 exclusion, and Master Corollary on concrete semigroups.
  - Analytic bounds and exact arbitrary-precision integer Master Corollary checks at $R = R_0(e)$ and $R_0(e) + 100$ for $e = 2..5$ (up to $m \approx 2.4 \times 10^{42}$).

---

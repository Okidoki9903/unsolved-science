# Resolution of Problem 14 from Bandura & Skaskiv (2015)

## 1. Problem Identification and Verbatim Statement

- **Source:** A. I. Bandura and O. B. Skaskiv, *Open problems for entire functions of bounded index in direction*, *Matematychni Studii* **43**(1), 2015, pp. 103–109 (DOI: `10.15330/ms.43.1.103-109`).
- **Target Problem:** **Problem 14** (p. 108), strictly disjoint from Problems 8, 9, 10, 11 (Conjecture 3), 12, and 16 (Conjecture 4).

### Verbatim Context and Problem Statement (pp. 103, 107–108)

An entire function $F(z)$, $z \in \mathbb{C}^n$, is called a function of bounded $L$-index in the direction $\mathbf{b} \in \mathbb{C}^n \setminus \{0\}$ (for a positive continuous function $`L : \mathbb{C}^n \to \mathbb{R}_+`$) if there exists $`m_0 \in \mathbb{Z}_+`$ such that for every $`m \in \mathbb{Z}_+`$ and every $z \in \mathbb{C}^n$,

$$
\frac{1}{m! L^m(z)} \left|\frac{\partial^m F(z)}{\partial \mathbf{b}^m}\right| \le \max\left\{\frac{1}{k! L^k(z)} \left|\frac{\partial^k F(z)}{\partial \mathbf{b}^k}\right| : 0 \le k \le m_0\right\},
$$

where $\frac{\partial^0 F(z)}{\partial \mathbf{b}^0} = F(z)$, $`\frac{\partial F(z)}{\partial \mathbf{b}} = \sum_{j=1}^n \frac{\partial F(z)}{\partial z_j} b_j = \langle \mathrm{grad}\, F, \overline{\mathbf{b}} \rangle`$, and $\frac{\partial^k F(z)}{\partial \mathbf{b}^k} = \frac{\partial}{\partial \mathbf{b}}\!\left(\frac{\partial^{k-1} F(z)}{\partial \mathbf{b}^{k-1}}\right)$ for $k \ge 2$.

Let $\pi$ be an entire function in $\mathbb{C}^n$ of genus $p$ with "planar" zeros:

$$
\pi(z) = \prod_{k=1}^{\infty} g\big(\langle z, a^k |a^k|^{-2} \rangle, p\big),
$$

where $g(u, p) = (1 - u) \exp\left\{u + \frac{u^2}{2} + \dots + \frac{u^p}{p}\right\}$ ($p \ne 0$), $g(u, 0) = 1 - u$, and $(a^k)$ is a sequence in $\mathbb{C}^n$ of genus $p$:

$$
\sum_{k=1}^{\infty} |a^k|^{-p-1} < +\infty, \qquad \sum_{k=1}^{\infty} |a^k|^{-p} = +\infty,
$$

ordered so that $|a^k| \le |a^{k+1}|$ ($k \ge 1$).

> **Problem 14.** For given $`\mathbf{b}_1 \nparallel \mathbf{b}_2`$ construct an entire function with 'planar' zeros of bounded $L$-index in the direction $`\mathbf{b}_1`$ and of unbounded $L$-index in the direction $`\mathbf{b}_2`$.

---

## 2. Literature Audit (2015–December 2026)

A systematic literature audit covering 2015 through December 2026 was conducted, including:

1. **O. B. Skaskiv (2018)**, *Progress in the open problems in theory of functions of bounded index*, *Matematychni Studii* **49**(1), pp. 109–112 (DOI: `10.15330/ms.49.1.109-112`): tracks resolutions of Problems 1–4, 6 (Conjecture 1, proved), 7 (Conjecture 2, partially proved), and 17 (partially answered). **Problem 14 is not resolved or claimed in this survey.**
2. **A. I. Bandura and O. B. Skaskiv (2016)**, *Entire functions of several variables of bounded index* (Lviv monograph / `arXiv:1508.07486`): develops sufficient conditions for bounded $L$-index in direction for functions with planar zeros under the single-ray condition (13), but does not construct a function resolving Problem 14.
3. **Follow-up works (2016–2026)** by Bandura, Skaskiv, Hural, Salo, Baksa, and collaborators (e.g., Hural 2019 on Problem 18 for $L \equiv 1$; Bandura–Skaskiv 2017 on directional logarithmic derivatives and zeros; Bandura–Salo–Skaskiv 2022–2024 on slice-holomorphic functions in the unit ball): none resolves Problem 14.

Problem 14 remained genuinely open through December 2026.

---

## 3. Complete Mathematical Resolution

We provide **two** explicit, universal constructions for any dimension $n \ge 2$ and any two linearly independent directions $`\mathbf{b}_1, \mathbf{b}_2 \in \mathbb{C}^n \setminus \{0\}`$ ($`\mathbf{b}_1 \nparallel \mathbf{b}_2`$). Both work simultaneously for **every** positive continuous function $`L : \mathbb{C}^n \to \mathbb{R}_+`$ (without any growth or regularity restriction on $L$).

### 3.1. Hermitian Orthogonal Projection

Using the standard Hermitian inner product $`\langle u, v \rangle = \sum_{j=1}^n u_j \overline{v_j}`$ and Euclidean norm $|u| = \sqrt{\langle u, u \rangle}$, define

$$
m_2 := \mathbf{b}_2 - \frac{\langle \mathbf{b}_2, \mathbf{b}_1 \rangle}{|\mathbf{b}_1|^2} \mathbf{b}_1, \qquad u_2 := \frac{m_2}{|m_2|}.
$$

Since $`\mathbf{b}_1 \ne 0`$ and $`\mathbf{b}_1 \nparallel \mathbf{b}_2`$, we have $`m_2 \ne 0`$, $`|u_2| = 1`$, $`\langle \mathbf{b}_1, u_2 \rangle = 0`$, and $`\langle \mathbf{b}_2, u_2 \rangle = |m_2| > 0`$.

Symmetrically, since $`\mathbf{b}_2 \ne 0`$ and $`\mathbf{b}_2 \nparallel \mathbf{b}_1`$, defining

$$
m_1 := \mathbf{b}_1 - \frac{\langle \mathbf{b}_1, \mathbf{b}_2 \rangle}{|\mathbf{b}_2|^2} \mathbf{b}_2, \qquad u_1 := \frac{m_1}{|m_1|}
$$

gives $`|u_1| = 1`$, $`\langle \mathbf{b}_2, u_1 \rangle = 0`$, and $`\langle \mathbf{b}_1, u_1 \rangle = |m_1| > 0`$.

### 3.2. Construction 1: Single-Ray Genus-0 Canonical Product (Satisfying (11), (12), and (13))

Define the triangular index sequence $`T_j = \frac{j(j-1)}{2}`$ ($j \ge 1$) and let $\mathrm{block}(k) = j$ for $`T_j \le k < T_{j+1}`$ ($`k \in \mathbb{Z}_+`$). Set

$$
a^k := 2^{\mathrm{block}(k)} u_2 \in \mathbb{C}^n \qquad (k = 0, 1, 2, \dots),
$$

so the vector $`2^j u_2`$ appears with multiplicity $j$ for every $j \ge 1$.

1. **Ordering and ray condition (13):** $|a^k| = 2^{\mathrm{block}(k)}$ is nondecreasing, and $`a^k = |a^k| u_2`$ lies on the single ray $`u_2`$.
2. **Genus $p = 0$ condition (12):** For every $J \ge 0$, the exact telescoping identity

$$
\sum_{j=1}^{J} \frac{j}{2^j} + \frac{J + 2}{2^J} = 2
$$

implies $`\sum_{k=0}^{N-1} |a^k|^{-1} \le 2`$ for all $N$, while $`\sum_{k=0}^{N-1} |a^k|^0 = N \to +\infty`$.
3. **Entire canonical product (11):** Since $`a^k |a^k|^{-2} = 2^{-\mathrm{block}(k)} u_2`$, the canonical product of genus $0$ is

$$
\pi(z) = \prod_{k=0}^{\infty} \left(1 - \langle z, a^k |a^k|^{-2} \rangle\right) = f(\langle z, u_2 \rangle), \qquad f(w) := \prod_{j=1}^{\infty} \left(1 - \frac{w}{2^j}\right)^j.
$$

Expanding the partial products into elementary symmetric sums $`e_k^{(N)}`$ satisfies $`0 \le e_k^{(N)} \le \frac{2^k}{k!}`$ (by induction on $N$ using $(S+r)^k \ge S^k + k S^{k-1} r$). Passing to monotone limits $`e_k = \lim_{N \to \infty} e_k^{(N)} \in [0, 2^k/k!]`$ yields a globally convergent power series $`f(w) = \sum_{k=0}^{\infty} (-1)^k e_k w^k`$ which is entire and coincides everywhere with the infinite product.
4. **Bounded $L$-index in direction $`\mathbf{b}_1`$:** Since $`\langle \mathbf{b}_1, u_2 \rangle = 0`$, the slice $`t \mapsto \pi(z + t \mathbf{b}_1) = f(\langle z, u_2 \rangle)`$ is constant for every $z \in \mathbb{C}^n$. Hence $`\frac{\partial^k \pi(z)}{\partial \mathbf{b}_1^k} = 0`$ for all $k \ge 1$, so the defining inequality holds with $`m_0 = 0`$ for **every** positive function $`L : \mathbb{C}^n \to \mathbb{R}_+`$.
5. **Unbounded $L$-index in direction $`\mathbf{b}_2`$:** For any integer $M \ge 1$, factor out the $M$-th block:

$$
f(w) = \left(1 - \frac{w}{2^M}\right)^M h_M(w), \qquad h_M(w) := \prod_{\substack{j=1 \\ j \ne M}}^{\infty} \left(1 - \frac{w}{2^j}\right)^j.
$$

The cofactor $`h_M`$ is entire (by the same elementary symmetric bound). At $w = 2^M$, every factor with $j < M$ is a nonzero integer $1 - 2^{M-j} \le -1$, while the tail starting at $`J_0 = 2M + 4`$ satisfies, by the telescoping identity and Bernoulli's product inequality $`\prod (1 - y_r) \ge 1 - \sum y_r`$,

$$
\prod_{k = T_{J_0}}^{N - 1} \left(1 - \frac{2^M}{2^{\mathrm{block}(k)}}\right) \ge 1 - \frac{2M + 5}{2^{M + 3}} \ge 1 - \frac{1}{2} = \frac{1}{2} > 0
$$

for all $`N \ge T_{J_0}`$ and $M \ge 1$. Passing to the limit gives $`h_M(2^M) \ne 0`$.

Now set $`z^{(M)} := 2^M u_2`$. Along $`\mathbf{b}_2`$, $`\langle z^{(M)} + t \mathbf{b}_2, u_2 \rangle = 2^M + |m_2| t`$, so

$$
\pi(z^{(M)} + t \mathbf{b}_2) = t^M \cdot \left(-\frac{|m_2|}{2^M}\right)^M h_M(2^M + |m_2| t).
$$

By repeated differentiation of $t \mapsto t^M H(t)$, we obtain $`\frac{\partial^k \pi}{\partial \mathbf{b}_2^k}(z^{(M)}) = 0`$ for $0 \le k < M$ and

$$
\frac{\partial^M \pi}{\partial \mathbf{b}_2^M}(z^{(M)}) = M! \left(-\frac{|m_2|}{2^M}\right)^M h_M(2^M) \ne 0.
$$

If $\pi$ had bounded $L$-index $`m_0`$ in direction $`\mathbf{b}_2`$, taking $`M = m_0 + 1`$ at $z = z^{(M)}$ would force a strictly positive left-hand side to be bounded above by $0$, a contradiction.

### 3.3. Construction 2: Non-Degenerate Two-Ray Genus-0 Product (Non-Constant in Both Directions)

To eliminate any potential degeneracy from constancy along $`\mathbf{b}_1`$, prepend a single hyperplane orthogonal to $`\mathbf{b}_2`$:

$$
\tilde{a}^0 := |m_1| u_1, \qquad \tilde{a}^{k+1} := 2^{\mathrm{block}(k)} u_2 \quad (k \ge 0),
$$

yielding the genus-$0$ canonical product

$$
\tilde{\pi}(z) := \left(1 - \frac{\langle z, u_1 \rangle}{|m_1|}\right) f(\langle z, u_2 \rangle).
$$

- Along $`\mathbf{b}_1`$, $`\tilde{\pi}(z + t \mathbf{b}_1) = \left(1 - \frac{\langle z, u_1 \rangle}{|m_1|} - t\right) f(\langle z, u_2 \rangle)`$ is a degree-$1$ polynomial in $t$ (with $`\frac{\partial \tilde{\pi}}{\partial \mathbf{b}_1}(0) = -f(0) = -1 \ne 0`$ and $`\frac{\partial^k \tilde{\pi}}{\partial \mathbf{b}_1^k} \equiv 0`$ for all $k \ge 2$). Hence $\tilde{\pi}$ is non-constant in $`\mathbf{b}_1`$ and has bounded $L$-index in $`\mathbf{b}_1`$ (with $`m_0 = 1`$) for **every** positive function $`L : \mathbb{C}^n \to \mathbb{R}_+`$.
- Along $`\mathbf{b}_2`$, for each $M \ge 1$ choose the shifted point

$$
\tilde{z}^{(M)} := 2^M u_2 - \frac{2^M \langle u_2, u_1 \rangle}{|m_1|} \mathbf{b}_1,
$$

which satisfies $`\langle \tilde{z}^{(M)}, u_2 \rangle = 2^M`$ and $`\langle \tilde{z}^{(M)}, u_1 \rangle = 0`$. Since $`\langle \mathbf{b}_2, u_1 \rangle = 0`$, the prefactor $`1 - \frac{\langle \tilde{z}^{(M)} + t \mathbf{b}_2, u_1 \rangle}{|m_1|} \equiv 1`$ identically in $t$. Thus $`\tilde{\pi}(\tilde{z}^{(M)} + t \mathbf{b}_2) = \pi(z^{(M)} + t \mathbf{b}_2)`$ has exact zero multiplicity $M$ at $t = 0$. In particular, taking $M = 1$ shows $\tilde{\pi}$ is non-constant in $`\mathbf{b}_2`$, and taking $`M = m_0 + 1`$ proves $\tilde{\pi}$ has unbounded $L$-index in $`\mathbf{b}_2`$ for **every** positive function $`L : \mathbb{C}^n \to \mathbb{R}_+`$.

---

## 4. Lean 4 Formalization Map

The entire proof is formalized from first principles in a single standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports) file: `PlanarZerosBoundedIndex.lean`.

| Section | Contents | Key Formalized Items |
| :--- | :--- | :--- |
| Section 1 | Rational numbers `Q` | Ordered field, `Q.abs`, `Q.archimedean`, `Q.exists_inv_nat_lt` |
| Section 2 | Real numbers `R` | Cauchy-sequence completion of `Q`, ordered field, `R.cauchy_converges`, `R.monotone_bdd_converges`, bisection `R.sqrt` |
| Section 3 | Complex numbers `C` | Field, conjugation, `C.abs`, triangle inequality `C.abs_add_le`, `C.cauchy_converges` |
| Section 4 | $\mathbb{C}^n$ (`Vec n`) | Hermitian `inner`, `vecNorm`, `Parallel`, `orthoVec`, `orthoUnit`, orthogonality theorems |
| Section 5 | Series & Complex Calculus | `hasSum_of_abs_le`, `expSeries_bdd`, `ExpBound`, `evalPS`, genuine $\varepsilon$-$\delta$ `HasComplexDerivAt`, `powerSeries_hasComplexDerivAt`, `HasNthComplexDeriv`, `hasNthComplexDeriv_pow_mul_zero`, `hasNthComplexDeriv_pow_mul_eq` |
| Section 6 | Genus-0 Infinite Products | `elemSym`, `elemSym_le_pow_div_fact`, `prodRangeC_eq_sumRangeC_elemSym`, `infProdFn`, `infProdFn_entire`, `prodRangeC_tendsTo_infProdFn` |
| Section 7 | Problem 14 Resolution | `blockOf`, `sumRangeR_radInv_le_two`, `radInv_tail_bound`, `one_sub_sum_le_prodRangeR`, `fBase_eq_factor_mul_hCofactor`, `hCofactor_ne_zero`, `HasDirectionalDeriv`, `HasBoundedLIndexInDir`, `problem14_single_ray_resolution`, `problem14_nonconstant_resolution` |

### Main Lean 4 Theorems and Verified Foundations

- `PlanarZeros.problem14_single_ray_resolution`
- `PlanarZeros.problem14_nonconstant_resolution`

Both compile under `leanprover/lean4:v4.36.0` with exit code `0`, zero warnings, and depend solely on the three standard Lean 4 kernel foundations `[propext, Classical.choice, Quot.sound]`.

---

## 5. Independent Verification

- **Lean 4 compiler check:** `elan run leanprover/lean4:v4.36.0 lean PlanarZerosBoundedIndex.lean` exits with code `0` and zero warnings.
- **Python verification script:** `verify_all.py` (stdlib-only) independently verifies the Hermitian projections, genus-0 sum identity, elementary symmetric bounds, Bernoulli cofactor lower bounds, directional derivative vanishing/non-vanishing for both constructions across multiple dimensions and weight functions $L$, and performs full hygiene checks on `PlanarZerosBoundedIndex.lean` and `REPORT.md`.

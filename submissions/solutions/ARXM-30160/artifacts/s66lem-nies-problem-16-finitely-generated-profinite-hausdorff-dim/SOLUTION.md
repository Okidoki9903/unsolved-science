# [ARXM-30160] Solution: Complete Characterization for Andre Nies's Problem 16 (Hausdorff Dimensions of Computable Subgroups in Topologically Finitely Generated Computable Profinite Groups)

## 1. Target Identification and Verbatim Primary-Source Statement

- **Unsolved Science Catalog ID:** `ARXM-30160`
- **Primary Source:** G. Barmpalias, N. Bazhenov, C. T. Chong, W. Dai, S. Gao, J. L. Goh, J. He, K. M. S. Ng, A. Nies, T. Slaman, R. Thornton, W. Wang, J. Yu, and L. Yu, *Open Problems in Computability Theory and Descriptive Set Theory*, `arXiv:2507.03972v1` (July 2025).
- **Downloaded Primary Source Path:** `<primary-source-archive>`
- **Supporting Reference Path:** E. Mayordomo and A. Nies, *Fractal dimensions and profinite groups*, `arXiv:2502.09995` (revised Feb 2026), `<primary-source-archive>`.
- **Exact Location:** Section 6 (*Andre Nies*), subsection *Profinite groups*, **Problem 16** (the 13th `\begin{problem}` environment in `Problem_List_arXiv.tex`, sharing the global `[theorem]` counter with 2 preceding `theorem` environments and 1 preceding `proposition` environment: $12 + 2 + 1 + 1 = 16$).

### Verbatim Problem Statement (`Problem_List_arXiv.tex`, Section 6)

> For each left $\Sigma_2$ real $r \in [0, 1]$ there is a computable profinite group and computable subgroup with Hausdorff dimension $r$.
>
> **Problem 16.** *Which values can occur for $r$ when $G$ is also topologically finitely generated?*

### Exact Formal Definitions and Quantifiers

Following Barnea–Shalev (1997) and Mayordomo–Nies (`arXiv:2502.09995`, Section 3):

1. **Computable profinite group.** A profinite group presented as an inverse limit
   $$G = \varprojlim_{n \ge 0} (L_n, p_n)$$
   of a computable inverse system of finite discrete groups $L_n$ ($L_0 = \{1\}$, $|L_n| \to \infty$ as $n \to \infty$) with uniformly computable group operations and uniformly computable surjective homomorphisms $p_n : L_{n+1} \to L_n$. Equivalently, $G$ is equipped with a computable descending chain of open normal subgroups $G = G_0 \ge G_1 \ge G_2 \ge \cdots$ with $\bigcap_{n \ge 0} G_n = \{1\}$ and $L_n \cong G / G_n$, via canonical projections $\pi_n : G \to L_n$. (If $G$ is finite, the only possible Hausdorff dimension is $0$, which is computable and hence left-$\Sigma_2^0$.)
2. **Canonical ultrametric.** For distinct $x, y \in G$, define
   $$d(x, y) := |L_n|^{-1}, \qquad \text{where } n = \max\{k \ge 0 : \pi_k(x) = \pi_k(y)\},$$
   and $d(x, x) := 0$. (Equivalently, $G$ is isometric to the path space $[T]$ of the level-wise uniformly branching tree $T$ with level $T_n = L_n$.)
3. **Computable closed subgroup.** A closed subgroup $U \le G$ whose projection sequence $U_n := \pi_n(U) \le L_n$ ($n \ge 0$) is uniformly computable (equivalently, the pruned subtree $S \subseteq T$ with $S_n = U_n$ is computable, so $U = \varprojlim_{n \ge 0} (U_n, p_n \upharpoonright U_{n+1})$). We also verify our upper bound for arbitrary $\Pi_1^0$ closed subgroups (where $S$ is a $\Pi_1^0$ subtree, so $|U_n|$ is uniformly right-c.e.).
4. **Topologically finitely generated.** There exists a finite subset $\{g_1, \dots, g_d\} \subseteq G$ such that the abstract subgroup $\langle g_1, \dots, g_d \rangle$ is dense in $G$; equivalently, $\pi_n(\langle g_1, \dots, g_d \rangle) = L_n$ for every $n \ge 0$. In both of our realizations, $d = 2$ and the generators are explicit computable paths in $G$.
5. **Left-$\Sigma_2^0$ real.** A real number $r \in \mathbb{R}$ whose lower Dedekind cut $\{q \in \mathbb{Q} : q < r\}$ is a $\Sigma_2^0$ subset of $\mathbb{Q}$.
6. **Hausdorff and packing dimension.** $\dim_H(U)$ and $\dim_P(U)$ denote the standard metric Hausdorff and packing dimensions of $U$ in the ultrametric space $(G, d)$.

---

## 3. Main Theorem and Complete Self-Contained Proof

### Main Theorem (Complete Resolution of Problem 16)

> **Main Theorem.** *The set of real numbers $r \in [0, 1]$ that occur as the Hausdorff dimension $\dim_H(U)$ of a computable closed subgroup $U$ of a topologically finitely generated computable profinite group $G$ is **precisely the set of all left-$\Sigma_2^0$ reals in $[0, 1]$**.*
>
> *Moreover, every left-$\Sigma_2^0$ real $r \in [0, 1]$ is simultaneously realized in each of the following two canonical 2-generated computable settings:*
>
> - **Theorem A (2-Generated Pro-$p$ Group with Canonical Jennings–Zassenhaus and Congruence Filtrations).** *For every prime $p \ge 2$, the topologically 2-generated computable pro-$p$ group*
>   $$W = C_p \hat{\wr} \mathbb{Z}_p \cong \mathbb{F}_p[[T]] \rtimes \mathbb{Z}_p$$
>   *has exact Jennings–Zassenhaus dimension series*
>   $$D_m(W) = T^{m-1}\mathbb{F}_p[[T]] \rtimes p^{\lceil \log_p m \rceil}\mathbb{Z}_p \qquad (m \ge 1).$$
>   *With respect to the computable inverse system $\mathcal{D}$ given by $L_n = W / D_{n+1}(W)$ ($n \ge 0$) and simultaneously with respect to the natural wreath-product congruence inverse system $\mathcal{W}$ given by $W_k = C_p \wr C_{p^k}$ ($k \ge 1$, $W_0 = \{1\}$), for every left-$\Sigma_2^0$ real $r \in [0, 1]$ there exists a computable closed abelian subgroup $U_R \le W$ such that*
>   $$\dim_H^{\mathcal{D}}(U_R) = \dim_H^{\mathcal{W}}(U_R) = r.$$
>   *More generally, for every computable sequence $(q_j)_{j \ge 1}$ of rationals in $[0, 1]$, there is a computable closed abelian subgroup $U_R \le W$ with $\dim_H^{\mathcal{D}}(U_R) = \dim_H^{\mathcal{W}}(U_R) = \liminf_{j \to \infty} q_j$ and $\dim_P^{\mathcal{D}}(U_R) = \limsup_{j \to \infty} q_j$.*
>
> - **Theorem B (Normal Computable Subgroups in a 2-Generated Profinite Group with Characteristic Filtration).** *The topologically 2-generated computable profinite group*
>   $$G = \prod_{k=1}^{\infty} \mathrm{Alt}(2k + 3), \qquad L_n = \prod_{k=1}^{n} \mathrm{Alt}(2k + 3) \quad (L_0 = \{1\}),$$
>   *whose filtration $G_n = \prod_{k > n} \mathrm{Alt}(2k + 3) = \bigcap \{N \trianglelefteq_o G : [G : N] \le (2n+3)!/2\}$ is canonical and characteristic, realizes every left-$\Sigma_2^0$ real $r \in [0, 1]$ as $\dim_H(U)$ of a **computable closed normal subgroup** $U = \prod_{k \in R} \mathrm{Alt}(2k + 3) \trianglelefteq G$.*

---

### Lemma 1 (Self-Contained Barnea–Shalev Formula)

**Lemma 1.** *Let $G = \varprojlim_{n \ge 0} (L_n, p_n)$ be a profinite group with $L_0 = \{1\}$ and $|L_n| \to \infty$, equipped with its canonical ultrametric $d$, and let $U \le G$ be a closed subgroup with projections $U_n = \pi_n(U) \le L_n$. Then*
$$\dim_H(U) = \liminf_{n \to \infty} \frac{\log |U_n|}{\log |L_n|}, \qquad \dim_P(U) = \limsup_{n \to \infty} \frac{\log |U_n|}{\log |L_{n-1}|}$$
*(with logarithms in any fixed base $> 1$, and taking $\dim_P$ over all $n$ with $|L_{n-1}| > 1$).*

*Proof.* Let $\alpha := \liminf_{n \to \infty} \frac{\log |U_n|}{\log |L_n|} \in [0, 1]$.

**Upper bound ($\dim_H(U) \le \alpha$).** Fix any $s > \alpha$ and any $\delta > 0$. Since $|L_n| \to \infty$ and $\liminf_{n \to \infty} \frac{\log |U_n|}{\log |L_n|} = \alpha < s$, there exists $n \ge 1$ such that $|L_n|^{-1} < \delta$ and $\frac{\log |U_n|}{\log |L_n|} < s$, i.e., $|U_n| \cdot |L_n|^{-s} < 1$. The $|U_n|$ clopen cosets $\{u G_n \cap U : u \in U_n\}$ cover $U$, and each has diameter $\le |L_n|^{-1} < \delta$. Therefore $\mathcal{H}^s_\delta(U) \le |U_n| \cdot |L_n|^{-s} < 1$. Letting $\delta \to 0^+$ yields $\mathcal{H}^s(U) \le 1 < \infty$, so $\dim_H(U) \le s$. Since $s > \alpha$ was arbitrary, $\dim_H(U) \le \alpha$.

**Lower bound ($\dim_H(U) \ge \alpha$).** If $\alpha = 0$, the inequality $\dim_H(U) \ge 0$ is trivial. Assume $\alpha > 0$, and fix any $s \in (0, \alpha)$. Then $|U_n| \ge |L_n|^s \to \infty$, so $U$ is infinite. Let $\mu_U$ be the unique normalized Haar probability measure on the compact group $U$; by translation invariance, each of the $|U_k|$ cosets of $U \cap G_k$ in $U$ has measure $\mu_U(u(U \cap G_k)) = |U_k|^{-1}$ (and every singleton has measure $0$ since $U$ is infinite). Choose $N \ge 1$ such that for all $k \ge N$, $\frac{\log |U_k|}{\log |L_k|} \ge s$, i.e., $|U_k|^{-1} \le |L_k|^{-s}$. Set $\delta_0 := |L_N|^{-1} > 0$.

Now let $E \subseteq U$ be any subset with $\mathrm{diam}(E) < \delta_0$. If $|E| \le 1$, then $\mu_U(E) = 0 = \mathrm{diam}(E)^s$. Otherwise $|E| \ge 2$, and since $\bigcap_{j \ge 0} G_j = \{1\}$, the integer
$$k := \max\{j \ge 0 : \pi_j(x) = \pi_j(y) \text{ for all } x, y \in E\}$$
is well-defined and finite. By definition of $k$, all elements of $E$ lie in a single coset of $U \cap G_k$, and there exist $x, y \in E$ with $\pi_k(x) = \pi_k(y)$ and $\pi_{k+1}(x) \neq \pi_{k+1}(y)$, whence
$$\mathrm{diam}(E) = d(x, y) = |L_k|^{-1}.$$
Because $|L_k|^{-1} = \mathrm{diam}(E) < \delta_0 = |L_N|^{-1}$ and $|L_j|$ is non-decreasing in $j$, we have $k > N$. Hence
$$\mu_U(E) \le |U_k|^{-1} \le |L_k|^{-s} = \mathrm{diam}(E)^s.$$
For any countable cover $\{E_i\}_{i \in I}$ of $U$ by sets of diameter $< \delta_0$, summing gives
$$\sum_{i \in I} \mathrm{diam}(E_i)^s \ge \sum_{i \in I} \mu_U(E_i) \ge \mu_U(U) = 1.$$
Thus $\mathcal{H}^s_{\delta_0}(U) \ge 1$, so $\mathcal{H}^s(U) \ge 1 > 0$ and $\dim_H(U) \ge s$. Letting $s \uparrow \alpha$ gives $\dim_H(U) \ge \alpha$.

For the packing dimension identity $\dim_P(U) = \overline{\dim}_B(U) = \limsup_{n \to \infty} \frac{\log |U_n|}{\log |L_{n-1}|}$, we use the exact formula proved in Mayordomo–Nies (`arXiv:2502.09995`, Theorem 3.1) for closed subgroups of profinite groups (level-wise uniformly branching subtrees). For any $\delta \in [|L_n|^{-1}, |L_{n-1}|^{-1})$, the minimal cover of $U$ by clopen balls of diameter $\le \delta$ has size $|U_n|$, giving $\overline{\dim}_B(U) = \limsup_{n \to \infty} \frac{\log |U_n|}{\log |L_{n-1}|}$, and because $U$ is homogeneous (translation-invariant), every nonempty open subset of $U$ has the same upper box dimension $\overline{\dim}_B(U)$, so by Tricot's theorem $\dim_P(U) = \overline{\dim}_B(U)$. $\square$

---

### Lemma 2 (Upper Bound: Every Realizable Dimension is Left-$\Sigma_2^0$)

**Lemma 2.** *Let $G = \varprojlim_{n \ge 0} (L_n, p_n)$ be any computable profinite group and let $U \le G$ be any computable (or more generally, $\Pi_1^0$) closed subgroup. Then $\dim_H(U) \in [0, 1]$ is a left-$\Sigma_2^0$ real.*

*Proof.* If $G$ is finite, $\dim_H(U) = 0$ is computable and hence left-$\Sigma_2^0$. Assume $|L_n| \to \infty$. Since $G$ is computable, $|L_n|$ is a computable function of $n$. Since $U$ is a computable (or $\Pi_1^0$) closed subgroup, the sequence of sizes $|U_n|$ is computable (respectively, uniformly right-c.e.: $|U_n| = \inf_s u(n, s)$ for a computable non-increasing integer sequence $u(n, s) \ge 1$, obtained by counting elements of $L_n$ that extend to level $n + s$ of the $\Pi_1^0$ tree of $U$). Note that $0 \le |U_n| \le |L_n|$ for all $n$, so $\dim_H(U) \in [0, 1]$.

By Lemma 1, $\dim_H(U) = \liminf_{n \to \infty} \frac{\log |U_n|}{\log |L_n|}$. For any rational $q \in \mathbb{Q}$:
- If $q < 0$, then $q < \dim_H(U)$ holds automatically.
- If $q \ge 1$, then $q < \dim_H(U)$ is false.
- If $q \in [0, 1)$, then
  $$q < \dim_H(U) \iff \exists a, b \in \mathbb{Z}_{>0}\; \exists N \in \mathbb{N}\; \left[\frac{a}{b} > q \;\land\; \forall n \ge N\; \forall s \in \mathbb{N}\; \Bigl(u(n, s)^b \ge |L_n|^a\Bigr)\right].$$
  Let us check both directions of this equivalence:
  - $(\Rightarrow)$ If $q < \dim_H(U)$, pick a rational $a/b \in (q, \dim_H(U))$ with $a, b \in \mathbb{Z}_{>0}$. Then there exists $N$ such that for all $n \ge N$, $\frac{\log |U_n|}{\log |L_n|} \ge \frac{a}{b}$, i.e., $|U_n|^b \ge |L_n|^a$. Since $u(n, s) \ge |U_n|$ for all $s$, we have $u(n, s)^b \ge |L_n|^a$ for all $n \ge N$ and $s \in \mathbb{N}$.
  - $(\Leftarrow)$ If $u(n, s)^b \ge |L_n|^a$ for all $s \in \mathbb{N}$, then taking the infimum over $s$ (achieved at some finite $s$ since $u(n, s) \in \mathbb{Z}_{\ge 1}$) gives $|U_n|^b \ge |L_n|^a$, hence $\frac{\log |U_n|}{\log |L_n|} \ge \frac{a}{b}$ for all $n \ge N$, so $\dim_H(U) \ge \frac{a}{b} > q$.

Because $u(n, s)^b \ge |L_n|^a$ is a computable relation of $(a, b, n, s)$, the inner block $\forall n \ge N\, \forall s\, (u(n, s)^b \ge |L_n|^a)$ is $\Pi_1^0$, and prefixing $\exists a, b, N$ makes $\{q \in \mathbb{Q} : q < \dim_H(U)\}$ a $\Sigma_2^0$ set. Hence $\dim_H(U)$ is a left-$\Sigma_2^0$ real in $[0, 1]$. $\square$

---

### Lemma 3 (True-Stage $\liminf$ Characterization of Left-$\Sigma_2^0$ Reals)

**Lemma 3.** *For every left-$\Sigma_2^0$ real $r \in [0, 1]$, there exists a computable sequence $(q_n)_{n \ge 0}$ of rationals in $[0, 1]$ such that $\liminf_{n \to \infty} q_n = r$.*

*Proof.* Fix a computable enumeration $(w_i)_{i \ge 0}$ of $\mathbb{Q} \cap [0, 1]$ with $w_0 = 1$, and fix the Cantor pairing bijection $\langle i, s \rangle = \frac{(i+s)(i+s+1)}{2} + s$ from $\mathbb{N}^2$ onto $\mathbb{N}$, with computable projections $e \mapsto (i(e), s(e))$. Since $\{q \in \mathbb{Q} : q < r\}$ is $\Sigma_2^0$, there exists a computable predicate $R(i, s, t)$ such that
$$w_i < r \iff \exists s \in \mathbb{N}\; \forall t \in \mathbb{N}\; R(i, s, t).$$
By replacing $R(0, s, t)$ with the condition $t < s$ (which preserves validity because $w_0 = 1 \not< r$ for every $r \in [0, 1]$), we guarantee that for every $s \in \mathbb{N}$, the index $e = \langle 0, s \rangle$ fails $R$ for the first time at stage $t = s$.

For each stage $n \in \mathbb{N}$, define the finite set of dead indices
$$D_n := \{e \le n : \exists t \le n\; \neg R(i(e), s(e), t)\},$$
with $D_{-1} := \emptyset$, and let $D := \bigcup_{n \ge 0} D_n$. Observe that $D_0 \subseteq D_1 \subseteq \cdots$ is a computable enumeration of $D$, and $D$ is **infinite** because $\langle 0, s \rangle \in D$ for all $s \in \mathbb{N}$. For each $e \in D$, let $d(e) := \min\{n \ge 0 : e \in D_n\}$ be its exact entry stage into $D$.

At each stage $n \ge 0$, define computably:
$$m(n) := \min\bigl(\{n\} \cup (D_n \setminus D_{n-1})\bigr),$$
$$q_n := \max\Bigl(\{0\} \cup \bigl\{w_{i(e)} : e < m(n) \text{ and } e \notin D_n\bigr\}\Bigr) \in \mathbb{Q} \cap [0, 1].$$

We prove $\liminf_{n \to \infty} q_n = r$ via the two matching bounds:

1. **Lower bound ($\liminf_{n \to \infty} q_n \ge r$).** If $r = 0$, then $q_n \ge 0$ for all $n$ gives $\liminf_{n \to \infty} q_n \ge 0$. Suppose $r > 0$, and fix any $w_i \in \mathbb{Q} \cap [0, 1]$ with $w_i < r$. Then there exists $s \in \mathbb{N}$ such that $e^* := \langle i, s \rangle \notin D$. Define
   $$N := \max\bigl(\{e^*\} \cup \{d(e) : e \le e^* \text{ and } e \in D\}\bigr) < \infty.$$
   For every stage $n > N$, no index $e \le e^*$ belongs to $D_n \setminus D_{n-1}$, and $n > e^*$, so $m(n) > e^*$. Since $e^* \notin D_n$, the index $e^*$ contributes $w_i$ to the maximum defining $q_n$, so $q_n \ge w_i$ for all $n > N$. Thus $\liminf_{n \to \infty} q_n \ge w_i$. Taking the supremum over all $w_i < r$ gives $\liminf_{n \to \infty} q_n \ge r$.

2. **Upper bound ($\liminf_{n \to \infty} q_n \le r$).** For any $N \in \mathbb{N}$, since $D$ is infinite and $D_N$ is finite, the set $D \setminus D_N$ is nonempty. Let
   $$e_N := \min(D \setminus D_N), \qquad n_N := d(e_N) > N.$$
   At stage $n = n_N$, we have $e_N \in D_n \setminus D_{n-1}$, whence $m(n) \le e_N$. Consider any index $e' < m(n) \le e_N$ with $e' \notin D_n$. Because $e' < e_N = \min(D \setminus D_N)$, if $e'$ belonged to $D$ then necessarily $e' \in D_N \subseteq D_n$, a contradiction. Therefore every $e' < m(n)$ with $e' \notin D_n$ satisfies $e' \notin D$, which implies $w_{i(e')} < r$. Consequently:
   - if $r = 0$, the set $\{e' < m(n) : e' \notin D_n\}$ is empty, so $q_{n_N} = 0 = r$;
   - if $r > 0$, every element in $\{0\} \cup \{w_{i(e')} : e' < m(n),\, e' \notin D_n\}$ is $\le r$, so $q_{n_N} \le r$.

   Since $n_N > N$ for every $N \in \mathbb{N}$, there are infinitely many $n$ with $q_n \le r$, proving $\liminf_{n \to \infty} q_n \le r$.

Combining (1) and (2) gives $\liminf_{n \to \infty} q_n = r$. $\square$

---

### Lemma 4 (Exact Steer-and-Hold Weighted Density Tracking)

**Lemma 4.** *Let $(w_k)_{k \ge 1}$ be a sequence of positive real weights such that $W_n := \sum_{k=1}^n w_k$ satisfies $W_n \to \infty$ and $\lim_{n \to \infty} w_n / W_n = 0$. Suppose further that for every rational $a/b \in \mathbb{Q} \cap (0, 1)$ ($a, b \in \mathbb{Z}_{>0}$) and every finite subset $F \subseteq \{1, \dots, n\}$, the inequality*
$$\frac{\sum_{k \in F} w_k}{W_n} < \frac{a}{b}$$
*is uniformly decidable in $(a, b, n, F)$. Let $(q_j)_{j \ge 1}$ be any computable sequence of rationals in $[0, 1]$ with $r := \liminf_{j \to \infty} q_j$ and $s := \limsup_{j \to \infty} q_j$. Then:*

1. *There exists a computable subset $R \subseteq \mathbb{N}_{\ge 1}$ such that $\rho_n := \frac{\sum_{k \le n,\, k \in R} w_k}{W_n}$ satisfies*
   $$\liminf_{n \to \infty} \rho_n = r \qquad \text{and} \qquad \limsup_{n \to \infty} \rho_n = s.$$
2. *In the uniform-weight case $w_k = 1$ for all $k \ge 1$, for any fixed integer $p \ge 2$, we can further ensure that on the power-of-$p$ subsequence $n = p^m$,*
   $$\liminf_{m \to \infty} \rho_{p^m} = r \qquad \text{and} \qquad \limsup_{m \to \infty} \rho_{p^m} = s.$$

*Proof.* For each $j \ge 1$, define the clamped rational target
$$\tilde{q}_j := \min\!\left(1 - \frac{1}{j+1},\; \max\!\left(\frac{1}{j+1},\; q_j\right)\right) \in \mathbb{Q} \cap \left[\frac{1}{j+1},\; 1 - \frac{1}{j+1}\right] \subset (0, 1).$$
Since $|\tilde{q}_j - q_j| \le \frac{1}{j+1} \to 0$, we have $\liminf_{j \to \infty} \tilde{q}_j = r$ and $\limsup_{j \to \infty} \tilde{q}_j = s$. Write $\tilde{q}_j = a_j / b_j$ in lowest terms ($a_j, b_j \in \mathbb{Z}_{>0}$).

Note the exact single-step transition identities for $\rho_n = \frac{\sum_{k \le n,\, k \in R} w_k}{W_n}$:
- Adding $n + 1 \in R$ gives
  $$\rho_{n+1} - \rho_n = \frac{(1 - \rho_n) w_{n+1}}{W_{n+1}} \in \left[0,\; \frac{w_{n+1}}{W_{n+1}}\right], \qquad 1 - \rho_{n+1} = (1 - \rho_n)\frac{W_n}{W_{n+1}}.$$
- Excluding $n + 1 \notin R$ gives
  $$\rho_n - \rho_{n+1} = \frac{\rho_n w_{n+1}}{W_{n+1}} \in \left[0,\; \frac{w_{n+1}}{W_{n+1}}\right], \qquad \rho_{n+1} = \rho_n \frac{W_n}{W_{n+1}}.$$

We construct $R \subseteq \mathbb{N}_{\ge 1}$ inductively in phases $j = 1, 2, \dots$ along a strictly increasing computable sequence of indices $1 = N_0 < N_1 < N_2 < \cdots$, initializing $1 \notin R$ (so $\rho_{N_0} = \rho_1 = 0$). Assume $R \cap \{1, \dots, N_{j-1}\}$ has been decided.

- **Subphase (a) — Monotone steer to $\tilde{q}_j$:**
  - If $\rho_{N_{j-1}} < \tilde{q}_j$: put consecutive indices $n = N_{j-1} + 1, N_{j-1} + 2, \dots$ into $R$ until the first index $M_j > N_{j-1}$ where $\rho_{M_j} \ge \tilde{q}_j$. Since $1 - \rho_{N_{j-1}+t} = (1 - \rho_{N_{j-1}}) \frac{W_{N_{j-1}}}{W_{N_{j-1}+t}} \to 0$ as $t \to \infty$ (because $W_n \to \infty$) and $\tilde{q}_j < 1$, such $M_j$ exists and is found computably using the exact decision test for $\rho_n < a_j/b_j$. Throughout $[N_{j-1}, M_j]$, $\rho_n$ is non-decreasing and
    $$\tilde{q}_j \le \rho_{M_j} \le \tilde{q}_j + \frac{w_{M_j}}{W_{M_j}}.$$
  - If $\rho_{N_{j-1}} \ge \tilde{q}_j$: exclude consecutive indices $n = N_{j-1} + 1, N_{j-1} + 2, \dots$ from $R$ until the first index $M_j > N_{j-1}$ where $\rho_{M_j} \le \tilde{q}_j$. Since $\rho_{N_{j-1}+t} = \rho_{N_{j-1}} \frac{W_{N_{j-1}}}{W_{N_{j-1}+t}} \to 0$ and $\tilde{q}_j > 0$, such $M_j$ exists and is found computably. Throughout $[N_{j-1}, M_j]$, $\rho_n$ is non-increasing and
    $$\tilde{q}_j - \frac{w_{M_j}}{W_{M_j}} \le \rho_{M_j} \le \tilde{q}_j.$$

- **Subphase (b) — Hold (for Part 2; omitted by setting $N_j := M_j$ for Part 1):**
  When $w_k = 1$, set $N_j := p^{\lceil \log_p M_j \rceil} \ge M_j$ (the least power of $p$ at least $M_j$). For each $n = M_j + 1, \dots, N_j$, include $n \in R$ if $\rho_{n-1} < \tilde{q}_j$, and exclude $n \notin R$ if $\rho_{n-1} \ge \tilde{q}_j$.

Let $\delta_j := \sup_{k \ge N_{j-1}} \frac{w_k}{W_k}$. Since $N_{j-1} \ge j \to \infty$ and $w_k / W_k \to 0$, we have $\delta_j \to 0$. By induction over $n \in [M_j, N_j]$, each hold step changes $\rho$ toward $\tilde{q}_j$ by at most $w_n / W_n \le \delta_j$, so $|\rho_n - \tilde{q}_j| \le \delta_j$ for all $n \in [M_j, N_j]$. Combining with monotonicity on $[N_{j-1}, M_j]$ and $|\rho_{N_{j-1}} - \tilde{q}_{j-1}| \le \delta_{j-1}$ (for $j \ge 2$), every $n \in [N_{j-1}, N_j]$ satisfies
$$\min(\tilde{q}_{j-1}, \tilde{q}_j) - \delta_{j-1} \le \rho_n \le \max(\tilde{q}_{j-1}, \tilde{q}_j) + \delta_{j-1},$$
while at $n = N_j$, $|\rho_{N_j} - \tilde{q}_j| \le \delta_j$. Since $\delta_j \to 0$:
$$\liminf_{n \to \infty} \rho_n = \liminf_{j \to \infty} \tilde{q}_j = r, \qquad \limsup_{n \to \infty} \rho_n = \limsup_{j \to \infty} \tilde{q}_j = s.$$
In Part 2, every $N_j$ is an exact power of $p$, so
$$r = \liminf_{n \to \infty} \rho_n \le \liminf_{m \to \infty} \rho_{p^m} \le \liminf_{j \to \infty} \rho_{N_j} = r,$$
and symmetrically $\limsup_{m \to \infty} \rho_{p^m} = s$. Finally, since $N_j \ge j$, membership $n \in R$ is decided by running phases $1, \dots, n$, so $R$ is computable. $\square$

---

### Lemma 5 (Exact Structure, 2-Generation, and Jennings–Zassenhaus Series of $W = C_p \hat{\wr} \mathbb{Z}_p$)

**Lemma 5.** *Fix any prime $p \ge 2$. Let $W := \mathbb{F}_p[[T]] \rtimes \mathbb{Z}_p$ be the completed wreath product $C_p \hat{\wr} \mathbb{Z}_p$, with group law*
$$(f, \alpha) \cdot (g, \beta) = \bigl(f + (1 + T)^\alpha g,\; \alpha + \beta\bigr),$$
*where $(1 + T)^\alpha = \sum_{k=0}^{\infty} \binom{\alpha}{k} T^k \in \mathbb{F}_p[[T]]^\times$ for $\alpha \in \mathbb{Z}_p$. Then:*

1. *The recursive Jennings–Zassenhaus dimension series $D_1(W) = W$, $D_m(W) = \overline{D_{\lceil m/p \rceil}(W)^p \cdot \prod_{i+j=m} [D_i(W), D_j(W)]}$ ($m \ge 2$) is given explicitly by*
   $$D_m(W) = T^{m-1} \mathbb{F}_p[[T]] \rtimes p^{\lceil \log_p m \rceil} \mathbb{Z}_p \qquad \text{for all } m \ge 1.$$
2. *Setting $e_n := \lceil \log_p(n+1) \rceil$ for $n \ge 0$, the finite quotients $L_n := W / D_{n+1}(W)$ ($L_0 = \{1\}$) are explicitly realized as*
   $$L_n = \bigl(\mathbb{F}_p[T]/(T^n)\bigr) \rtimes \bigl(\mathbb{Z} / p^{e_n} \mathbb{Z}\bigr), \qquad |L_n| = p^{n + e_n},$$
   *forming a computable inverse system of finite $p$-groups with computable epimorphisms $p_n : L_{n+1} \to L_n$. Likewise, the wreath-product congruence quotients $W_k := (\mathbb{F}_p[T]/(T^{p^k})) \rtimes (\mathbb{Z}/p^k\mathbb{Z}) \cong C_p \wr C_{p^k}$ ($k \ge 1$, $W_0 = \{1\}$) have $|W_k| = p^{p^k + k}$ and form a computable inverse system with inverse limit $W$.*
3. *$W$ is topologically 2-generated by the computable elements $a := (1, 0)$ and $t := (0, 1)$.*

*Proof.* First observe that in $\mathbb{F}_p[[T]]$ (characteristic $p$), for every $e \ge 0$ and $\alpha \in \mathbb{Z}_p$:
$$(1 + T)^{p^e \alpha} - 1 = \bigl((1 + T)^\alpha\bigr)^{p^e} - 1 = \bigl((1 + T)^\alpha - 1\bigr)^{p^e} \in T^{p^e} \mathbb{F}_p[[T]],$$
because $(1 + T)^\alpha - 1 = \alpha T + \binom{\alpha}{2} T^2 + \cdots \in T \mathbb{F}_p[[T]]$. In particular, for any $n \ge 1$ and $e_n = \lceil \log_p(n+1) \rceil$, we have $p^{e_n} \ge n + 1 > n$, so $(1 + T)^{p^{e_n}} = 1 + T^{p^{e_n}} \equiv 1 \pmod{T^n}$, confirming that $\mathbb{Z}/p^{e_n}\mathbb{Z}$ acts well-definedly on $\mathbb{F}_p[T]/(T^n)$ (and similarly $(1+T)^{p^k} \equiv 1 \pmod{T^{p^k}}$ for $W_k$).

Next, direct computation in $W$ gives $(f, \alpha)^{-1} = (-(1+T)^{-\alpha} f,\, -\alpha)$, and hence two exact algebraic identities:
- **Exact commutator identity:**
  $$\bigl[(f_1, \alpha_1),\, (f_2, \alpha_2)\bigr] = (f_1, \alpha_1)^{-1}(f_2, \alpha_2)^{-1}(f_1, \alpha_1)(f_2, \alpha_2) = \Bigl((1+T)^{-\alpha_1-\alpha_2}\bigl(((1+T)^{\alpha_1}-1)f_2 - ((1+T)^{\alpha_2}-1)f_1\bigr),\; 0\Bigr).$$
- **Exact $p$-th power identity:** Letting $X = (1+T)^\alpha$, induction on $r$ gives $(f, \alpha)^r = \bigl((1 + X + \dots + X^{r-1})f,\, r\alpha\bigr)$. For $r = p$, in characteristic $p$ we have $1 + X + \dots + X^{p-1} = \frac{X^p - 1}{X - 1} = (X - 1)^{p-1}$ (which is $0$ when $X = 1$, i.e., $\alpha = 0$), so
  $$(f, \alpha)^p = \Bigl(\bigl((1+T)^\alpha - 1\bigr)^{p-1} f,\; p\alpha\Bigr).$$

**Proof of (1).** Set $H_m := T^{m-1}\mathbb{F}_p[[T]] \rtimes p^{\lceil \log_p m \rceil}\mathbb{Z}_p$. Since $p^{\lceil \log_p m \rceil} \ge m > m-1$, $H_m$ is a closed normal subgroup of $W$. For $m = 1$, $\lceil \log_p 1 \rceil = 0$ so $H_1 = W = D_1(W)$. Now let $m \ge 2$ and assume $D_k(W) = H_k$ for all $1 \le k < m$. Note first the exact ceiling-logarithm identity for $k := \lceil m/p \rceil \in \{1, \dots, m-1\}$ and $e := \lceil \log_p k \rceil$:
$$p^{e+1} \ge p k \ge m \quad \text{and} \quad p^e < m \text{ when } e = 0 \text{ (since } m \ge 2\text{)}, \text{ while for } e \ge 1,\; p^{e-1} < k = \lceil m/p \rceil \implies p^{e-1} < m/p \implies p^e < m.$$
Hence $e + 1 = \lceil \log_p m \rceil$.

- **$D_{\lceil m/p \rceil}(W)^p \subseteq H_m$:** Take $(T^{k-1} f,\, p^e \alpha) \in H_k = D_k(W)$. By the $p$-th power identity, its $p$-th power is $\bigl(((1+T)^{p^e \alpha} - 1)^{p-1} T^{k-1} f,\; p^{e+1}\alpha\bigr)$. The second coordinate lies in $p^{e+1}\mathbb{Z}_p = p^{\lceil \log_p m \rceil}\mathbb{Z}_p$. For the first coordinate, $((1+T)^{p^e \alpha} - 1)^{p-1} \in T^{(p-1)p^e}\mathbb{F}_p[[T]]$, and since $p^e \ge k$,
  $$(p - 1) p^e + (k - 1) \ge (p - 1) k + k - 1 = pk - 1 \ge m - 1.$$
  Thus the $p$-th power lies in $H_m$.
- **$[D_i(W), D_j(W)] \subseteq H_m$ for $i, j \ge 1$, $i + j = m$:** Let $a = \lceil \log_p i \rceil$ and $b = \lceil \log_p j \rceil$, so $p^a \ge i$ and $p^b \ge j$. Take $(T^{i-1} f, p^a \alpha) \in H_i$ and $(T^{j-1} g, p^b \beta) \in H_j$. By the commutator identity, the second coordinate is $0$, and since $(1+T)^{-p^a\alpha - p^b\beta}$ is a unit in $\mathbb{F}_p[[T]]$, the $T$-valuation of the first coordinate is at least
  $$\min(p^b + i - 1,\; p^a + j - 1) \ge \min(j + i - 1,\; i + j - 1) = m - 1.$$
  Thus $[D_i(W), D_j(W)] \subseteq H_m$. Since $H_m$ is a closed subgroup, $D_m(W) \subseteq H_m$.
- **$H_m \subseteq D_m(W)$:** For every $f \in \mathbb{F}_p[[T]]$, taking $i = m - 1, j = 1$ gives
  $$\bigl[(T^{m-2} f,\, 0),\, (0, 1)\bigr] = \bigl(-(1+T)^{-1} T^{m-1} f,\; 0\bigr) \in [D_{m-1}(W), D_1(W)] \subseteq D_m(W).$$
  Because $-(1+T)^{-1}$ is a unit in $\mathbb{F}_p[[T]]$, this yields $T^{m-1}\mathbb{F}_p[[T]] \times \{0\} \subseteq D_m(W)$. Also $(0, p^e) \in H_k = D_k(W)$, so $(0, p^e)^p = (0, p^{e+1}) = (0, p^{\lceil \log_p m \rceil}) \in D_m(W)$; taking closure yields $\{0\} \times p^{\lceil \log_p m \rceil}\mathbb{Z}_p \subseteq D_m(W)$. Thus $H_m \subseteq D_m(W)$, completing the induction.

**Proof of (2).** Immediate from (1), as $D_{n+1}(W) = T^n \mathbb{F}_p[[T]] \rtimes p^{e_n}\mathbb{Z}_p$ gives $W / D_{n+1}(W) \cong (\mathbb{F}_p[T]/(T^n)) \rtimes (\mathbb{Z}/p^{e_n}\mathbb{Z})$ of order $p^{n + e_n}$, with computable multiplication and computable reduction epimorphisms $p_n : L_{n+1} \to L_n$ (noting $e_{n+1} \ge e_n$). The same holds for $W_k$ with $p^{p^k + k}$ elements.

**Proof of (3).** Fix any $n \ge 1$ and consider the images $\bar{a} = (1, 0)$ and $\bar{t} = (0, 1)$ in $L_n$. Clearly $\langle \bar{t} \rangle = \{0\} \times (\mathbb{Z}/p^{e_n}\mathbb{Z})$. For every $j \in \{0, \dots, n-1\}$, conjugating $\bar{a}$ by $\bar{t}^j$ gives $\bar{t}^j \bar{a} \bar{t}^{-j} = ((1+T)^j, 0) \in \langle \bar{a}, \bar{t} \rangle$. By the binomial theorem,
$$T^r = \bigl((1+T) - 1\bigr)^r = \sum_{j=0}^{r} (-1)^{r-j} \binom{r}{j} (1+T)^j \qquad (0 \le r < n),$$
so $(T^r, 0) \in \langle \bar{a}, \bar{t} \rangle$ for all $0 \le r < n$. Since $\{1, T, \dots, T^{n-1}\}$ is an $\mathbb{F}_p$-basis of $\mathbb{F}_p[T]/(T^n)$, we obtain $\langle \bar{a}, \bar{t} \rangle = L_n$ for every $n \ge 1$. Hence $\overline{\langle a, t \rangle} = W$. $\square$

---

### Lemma 6 (2-Generation, Characteristic Filtration, and Weight Bound for $G = \prod_{k \ge 1} \mathrm{Alt}(2k+3)$)

**Lemma 6.** *Let $m_k := 2k + 3$ ($k \ge 1$), $S_k := \mathrm{Alt}(m_k)$, $G := \prod_{k=1}^{\infty} S_k$, and $L_n := \prod_{k=1}^{n} S_k$ ($L_0 = \{1\}$) with canonical projection epimorphisms $p_n : L_{n+1} \to L_n$. Then:*

1. *For every odd $m \ge 5$, $x_m := (1\; 2\; 3)$ and $y_m := (1\; 2\; \dots\; m)$ belong to $\mathrm{Alt}(m)$ and satisfy $\langle x_m, y_m \rangle = \mathrm{Alt}(m)$.*
2. *The profinite group $G$ is topologically 2-generated by the computable elements $\mathbf{x} := (x_{m_k})_{k \ge 1}$ and $\mathbf{y} := (y_{m_k})_{k \ge 1}$.*
3. *The filtration $G_n := \prod_{k > n} S_k$ is canonical and characteristic: for every $n \ge 1$,*
   $$G_n = \bigcap \bigl\{N \trianglelefteq_o G : [G : N] \le m_n!/2\bigr\}.$$
4. *Setting $w_k := \log_2 |S_k| = \log_2(m_k!/2)$ and $W_n := \sum_{k=1}^n w_k$, we have $W_n \to \infty$ and $w_k / W_k \le 16/k$ for all $k \ge 5$. Moreover, for any $a, b \in \mathbb{Z}_{>0}$ and $F \subseteq \{1, \dots, n\}$,*
   $$\frac{\sum_{k \in F} w_k}{W_n} < \frac{a}{b} \iff \left(\prod_{k \in F} \frac{m_k!}{2}\right)^b < \left(\prod_{k=1}^{n} \frac{m_k!}{2}\right)^a,$$
   *which is an exact decidable integer comparison.*

*Proof.*
**(1)** Since $m$ is odd, both the $3$-cycle $x_m$ and the $m$-cycle $y_m$ are even permutations. Let $H := \langle x_m, y_m \rangle \le \mathrm{Alt}(m)$. For each $0 \le i \le m - 3$, conjugating $x_m$ by $y_m^i$ gives the consecutive $3$-cycle $y_m^i x_m y_m^{-i} = (i+1\;\; i+2\;\; i+3) \in H$. We prove by induction on $\ell \in \{3, \dots, m\}$ that $\mathrm{Alt}(\{1, \dots, \ell\}) \le H$. Base $\ell = 3$: $\mathrm{Alt}(\{1, 2, 3\}) = \langle (1\; 2\; 3) \rangle \le H$. Inductive step $\ell \to \ell + 1$ ($\ell \ge 3$): by hypothesis $\mathrm{Alt}(\{1, \dots, \ell\}) \le H$, and we also have $c := (\ell - 1\;\; \ell\;\; \ell + 1) \in H$. For any two distinct elements $u, v \in \{1, \dots, \ell\}$:
- if $\ell = 3$, conjugating $(2\; 3\; 4)$ by the three elements of $\mathrm{Alt}(\{1, 2, 3\})$ gives $(2\; 3\; 4)$, $(3\; 1\; 4)$, and $(1\; 2\; 4)$, and taking inverses yields all $3$-cycles $(u\; v\; 4)$;
- if $\ell \ge 4$, $\mathrm{Alt}(\{1, \dots, \ell\})$ acts $2$-transitively on $\{1, \dots, \ell\}$ (given distinct $u, v \in \{1, \dots, \ell\}$, pick any permutation $\sigma$ of $\{1, \dots, \ell\}$ mapping $(\ell-1, \ell) \mapsto (u, v)$; if $\sigma$ is odd, pre-compose with a transposition of two elements in $\{1, \dots, \ell\} \setminus \{u, v\}$, which is nonempty since $\ell \ge 4$, to obtain an even permutation $\tau \in \mathrm{Alt}(\{1, \dots, \ell\})$ sending $(\ell-1, \ell) \mapsto (u, v)$), so $\tau c \tau^{-1} = (u\; v\; \ell+1) \in H$.

Thus $H$ contains every $3$-cycle in $\{1, \dots, \ell+1\}$, and since $3$-cycles generate $\mathrm{Alt}(\{1, \dots, \ell+1\})$, the induction holds. At $\ell = m$, $H = \mathrm{Alt}(m)$.

**(2)** Since $m_k = 2k + 3 \ge 5$ is strictly increasing, the groups $S_k = \mathrm{Alt}(m_k)$ are pairwise non-isomorphic finite non-abelian simple groups (with strictly increasing orders $m_k!/2$). We show by induction on $n \ge 1$ that $K_n := \pi_n(\langle \mathbf{x}, \mathbf{y} \rangle) = L_n = S_1 \times \dots \times S_n$. Base $n = 1$ is Part (1). For $n \ge 2$, let $A := L_{n-1} = S_1 \times \dots \times S_{n-1}$ and $B := S_n$. By induction and Part (1), $K_n \le A \times B$ projects surjectively onto both $A$ and $B$. Define normal subgroups $N_1 := \{a \in A : (a, 1) \in K_n\} \trianglelefteq A$ and $N_2 := \{b \in B : (1, b) \in K_n\} \trianglelefteq B$. By Goursat's Lemma, the map $a N_1 \mapsto b N_2$ (for $(a, b) \in K_n$) is a group isomorphism $A / N_1 \xrightarrow{\sim} B / N_2$. Because $B = S_n$ is simple, either $N_2 = B$ or $N_2 = \{1\}$.
- If $N_2 = \{1\}$, then $A / N_1 \cong S_n$. However, every normal subgroup of a finite direct product $A = S_1 \times \dots \times S_{n-1}$ of non-abelian simple groups is a subproduct $\prod_{k \in I} S_k$ (if $N \trianglelefteq A$ has a nontrivial element $(g_1, \dots, g_{n-1})$ with $g_j \neq 1$, then since $S_j$ is non-abelian simple there exists $h_j \in S_j$ with $[g_j, h_j] \neq 1$, so $[(g_1, \dots, g_{n-1}),\, (1, \dots, h_j, \dots, 1)] \in N \cap S_j$ is nontrivial, forcing $S_j \le N$ by simplicity of $S_j$). Thus every quotient of $A$ is isomorphic to $\prod_{k \notin I} S_k$, which cannot be isomorphic to $S_n$ because $S_n \not\cong S_k$ for all $k < n$. Contradiction.
- Hence $N_2 = B = S_n$, which means $\{1\} \times S_n \le K_n$. Together with surjectivity of $K_n \to A$, this yields $K_n = A \times S_n = L_n$.

Thus $\overline{\langle \mathbf{x}, \mathbf{y} \rangle} = G$.

**(3)** Any open normal subgroup $N \trianglelefteq_o G$ contains $\prod_{k > M} S_k$ for some $M$, so $N$ corresponds to a normal subgroup of $L_M = S_1 \times \dots \times S_M$. By the subproduct classification of normal subgroups proved in (2), $N = \prod_{k \notin F} S_k$ for a unique finite subset $F \subseteq \mathbb{N}_{\ge 1}$, with $[G : N] = \prod_{k \in F} |S_k|$. Because $|S_k| = m_k!/2$ is strictly increasing in $k$, $[G : N] \le m_n!/2$ implies $F \subseteq \{1, \dots, n\}$ (and for each $k \in \{1, \dots, n\}$, $F = \{k\}$ realizes index $|S_k| \le m_n!/2$). Therefore $\bigcap \{N \trianglelefteq_o G : [G : N] \le m_n!/2\} = \prod_{k > n} S_k = G_n$. Since this characterization uses only group-theoretic indices, $G_n$ is characteristic in $G$.

**(4)** For every odd $m = 2t + 1 \ge 5$, splitting $m! / 2 = \frac{1}{2} \cdot 2 \cdot \prod_{i \in \{1, \dots, m\} \setminus \{2\}} i \ge \prod_{i=t+1}^{2t+1} i \ge (t+1)^{t+1} > (m/2)^{m/2}$, we get
$$w_j = \log_2(m_j!/2) \ge \frac{2j+3}{2} \log_2\!\left(\frac{2j+3}{2}\right) \qquad (\forall j \ge 1).$$
For every $k \ge 5$, summing over the $\lfloor k/2 \rfloor + 1 \ge k/2$ indices $j \in \{\lceil k/2 \rceil, \dots, k\}$ (each satisfying $2j + 3 \ge k + 3 \ge 8$) yields
$$W_k \ge \frac{k}{2} \cdot \frac{k+3}{2} \log_2\!\left(\frac{k+3}{2}\right).$$
Meanwhile, since $m_k!/2 < m_k^{m_k}$, $2k + 3 < 2(k + 3)$, and $\frac{k+3}{2} \ge 4 \implies \log_2(2k+3) < \log_2\!\left(\frac{k+3}{2}\right) + 2 \le 2\log_2\!\left(\frac{k+3}{2}\right)$, we have
$$w_k < (2k+3)\log_2(2k+3) \le 4(k+3)\log_2\!\left(\frac{k+3}{2}\right).$$
Dividing gives $w_k / W_k \le 16 / k$ for all $k \ge 5$. The exact integer equivalence follows immediately by exponentiating base $2$. $\square$

---

### Proof of the Main Theorem, Theorem A, and Theorem B

- **Necessity (Upper Bound):** By Lemma 2, for every computable profinite group $G$ (in particular, every topologically finitely generated one) and every computable closed subgroup $U \le G$, $\dim_H(U)$ is a left-$\Sigma_2^0$ real in $[0, 1]$.

- **Proof of Theorem A (Sufficiency in $W = C_p \hat{\wr} \mathbb{Z}_p$):** Fix any prime $p \ge 2$ and any left-$\Sigma_2^0$ real $r \in [0, 1]$. By Lemma 3, choose a computable sequence $(q_j)_{j \ge 1}$ in $\mathbb{Q} \cap [0, 1]$ with $\liminf_{j \to \infty} q_j = r$ (more generally, take any computable sequence $(q_j)$ with $\liminf q_j = r$ and $\limsup q_j = s$). Apply Lemma 4(2) with uniform weights $w_k = 1$ ($k \ge 1$) to obtain a computable set $R_1 \subseteq \mathbb{N}_{\ge 1}$ with $\liminf_n \rho_n = \liminf_m \rho_{p^m} = r$ and $\limsup_n \rho_n = s$. Shift indices by $1$ to set $R := \{k - 1 : k \in R_1\} \subseteq \mathbb{N}_{\ge 0}$, so $|R \cap \{0, \dots, n-1\}| / n = \rho_n$ for all $n \ge 1$.

  In $W = \mathbb{F}_p[[T]] \rtimes \mathbb{Z}_p$ (which is computable and topologically 2-generated by Lemma 5), define
  $$U_R := \Bigl\{\sum_{k \in R} c_k T^k : c_k \in \mathbb{F}_p\Bigr\} \times \{0\} \le W.$$
  Because $\mathbb{F}_p[[T]] \times \{0\}$ is an abelian closed subgroup of $W$ with coordinatewise addition, $U_R$ is a closed abelian subgroup of $W$. Its projection to $L_n = W / D_{n+1}(W)$ ($n \ge 1$) is
  $$(U_R)_n = \Bigl\{\sum_{\substack{k \in R \\ 0 \le k < n}} c_k T^k : c_k \in \mathbb{F}_p\Bigr\} \times \{0\} \le L_n,$$
  which is uniformly decidable in $n$ (an element $(f \bmod T^n,\, \alpha \bmod p^{e_n}) \in L_n$ lies in $(U_R)_n$ iff $\alpha \equiv 0 \pmod{p^{e_n}}$ and every nonzero coefficient of $f$ has degree $k \in R$) and has order $|(U_R)_n| = p^{|R \cap \{0, \dots, n-1\}|}$. By Lemmas 1 and 5:
  $$\dim_H^{\mathcal{D}}(U_R) = \liminf_{n \to \infty} \frac{\log_p |(U_R)_n|}{\log_p |L_n|} = \liminf_{n \to \infty} \frac{|R \cap \{0, \dots, n-1\}|}{n + \lceil \log_p(n+1) \rceil} = \liminf_{n \to \infty} \rho_n = r,$$
  $$\dim_P^{\mathcal{D}}(U_R) = \limsup_{n \to \infty} \frac{\log_p |(U_R)_n|}{\log_p |L_{n-1}|} = \limsup_{n \to \infty} \frac{|R \cap \{0, \dots, n-1\}|}{(n-1) + \lceil \log_p n \rceil} = \limsup_{n \to \infty} \rho_n = s,$$
  since $\frac{\lceil \log_p(n+1) \rceil}{n} \to 0$ and $\frac{n - 1 + \lceil \log_p n \rceil}{n} \to 1$. Similarly, with respect to the congruence filtration $\mathcal{W}$ ($W_k = C_p \wr C_{p^k}$), $|(U_R)_{W_k}| = p^{|R \cap \{0, \dots, p^k - 1\}|}$ and $|W_k| = p^{p^k + k}$, so
  $$\dim_H^{\mathcal{W}}(U_R) = \liminf_{k \to \infty} \frac{|R \cap \{0, \dots, p^k - 1\}|}{p^k + k} = \liminf_{k \to \infty} \rho_{p^k} = r.$$

- **Proof of Theorem B (Normal Subgroups in $G = \prod_{k \ge 1} \mathrm{Alt}(2k+3)$):** Given any left-$\Sigma_2^0$ real $r \in [0, 1]$, let $(q_j)_{j \ge 1}$ be a computable rational sequence in $[0, 1]$ with $\liminf_{j \to \infty} q_j = r$ (Lemma 3). By Lemma 6(4), the weights $w_k = \log_2((2k+3)!/2)$ satisfy $W_n \to \infty$, $w_k / W_k \le 16/k \to 0$, and exact decidability of $\frac{\sum_{k \in F} w_k}{W_n} < \frac{a}{b}$ via integer exponentiation. Apply Lemma 4(1) to obtain a computable set $R \subseteq \mathbb{N}_{\ge 1}$ with $\liminf_{n \to \infty} \frac{\sum_{k \le n,\, k \in R} w_k}{W_n} = r$.

  Define $U := \prod_{k \in R} \mathrm{Alt}(2k+3) \trianglelefteq G$ (identifying missing coordinates with $\{1\}$). Then $U$ is a closed normal subgroup of $G$ whose projection to $L_n = \prod_{k=1}^n \mathrm{Alt}(2k+3)$ is $U_n = \prod_{k \le n,\, k \in R} \mathrm{Alt}(2k+3)$, which is uniformly computable in $n$ (check whether coordinates $k \notin R$ equal the identity permutation). By Lemma 1,
  $$\dim_H(U) = \liminf_{n \to \infty} \frac{\log_2 |U_n|}{\log_2 |L_n|} = \liminf_{n \to \infty} \frac{\sum_{k \le n,\, k \in R} w_k}{W_n} = r.$$
  By Lemma 6(2)–(3), $G$ is topologically 2-generated and its filtration is canonical and characteristic. $\square$

---

## 4. Lean 4 + Mathlib4 Formalization Blueprint

Every component of the proof uses standard finite-group, real-analysis, and computability primitives directly supported in Mathlib4:

1. **`ComputableProfinite/Defs.lean`**
   - Define `ComputableInverseSystem` as a structure bundling `L : Nat -> Type`, `[Fintype (L n)]`, `[Group (L n)]`, `p : ∀ n, L (n+1) →* L n` with `Surjective (p n)`, plus computable encodings `Equiv (L n) (Fin (Fintype.card (L n)))` and `Primrec` / `Computable` witnesses for multiplication and `p`.
   - Define `ProfiniteLimit` via `Subgroup` of `∀ n, L n` (compatible threads), ultrametric `Dist` (`(Fintype.card (L n) : ℝ)⁻¹`), and `ComputableClosedSubgroup`.
2. **`ComputableProfinite/BarneaShalev.lean`**
   - Formalize **Lemma 1** using Mathlib4's `MeasureTheory.dimH` (`hausdorffDim`) and `ProbabilityTheory` / Haar probability measure on compact groups (`MeasureTheory.Measure.haarMeasure`), implementing the exact 10-line Mass Distribution Principle proof.
   - Formalize **Lemma 2** (`Sigma2LeftReal` predicate on `ℝ` via `Computable` relations on `ℚ`).
3. **`ComputableProfinite/TrueStageLimInf.lean`**
   - Formalize **Lemma 3** (`exists_computable_rat_seq_liminf_eq`) using `Nat.pair` / `Nat.unpair` (`Mathlib.Data.Nat.Pairing`), `Filter.liminf`, and `Computable` (`Mathlib.Computability.Primrec`).
   - Formalize **Lemma 4** (`steer_and_hold_density`) using `ℚ` (`Rat`), proving exact monotone bounds on each phase `[N (j-1), N j]`.
4. **`ComputableProfinite/WreathProP.lean`**
   - Construct `L_n` explicitly as `SemidirectProduct` (`Mathlib.GroupTheory.SemidirectProduct`) of `(Polynomial (ZMod p) ⧸ Ideal.span {X^n})` and `ZMod (p ^ ceilLog p (n+1))`.
   - Prove the exact commutator and $p$-th power identities via `CharP.add_pow_char` and `geom_sum_mul`.
   - Prove **Lemma 5** (`jenningsZassenhaus_eq` and `two_generated_Ln`).
5. **`ComputableProfinite/AltProduct.lean`**
   - Prove **Lemma 6(1)** (`alternatingGroup_two_gen` for odd `m ≥ 5`) using `Equiv.Perm.alternatingGroup` and `Equiv.Perm.closure_three_cycles_eq_alternating`.
   - Prove **Lemma 6(2)** (Goursat's Lemma + normal subgroups of direct products of non-abelian simple groups, using `alternatingGroup.isSimpleGroup_five` / `isSimpleGroup` for $m \ge 5$).
   - Prove **Lemma 6(4)** (`weight_ratio_le_16_div`) by elementary `Nat.factorial` inequalities.
6. **`ComputableProfinite/Main.lean`**
   - Assemble **Main Theorem**, **Theorem A**, and **Theorem B** with zero `sorry`s.

---

## 5. Verification Summary (`verify.py`)

`verify.py` (stdlib-only, zero bare `assert`, single-threaded) independently verifies:
- Exact group axioms, commutator identity, $p$-th power identity, surjectivity of projections, 2-generation, and exact recursive computation of the entire Jennings–Zassenhaus series $D_m(L_n)$ matching $T^{m-1}\mathbb{F}_p[T]/(T^n) \rtimes p^{\lceil \log_p m \rceil}(\mathbb{Z}/p^{e_n}\mathbb{Z})$ for $p \in \{2, 3, 5\}$.
- Exact 2-generation of $\mathrm{Alt}(5)$ (order $60$) and $\mathrm{Alt}(7)$ (order $2520$), Goursat direct-factor witnesses on $\mathrm{Alt}(5) \times \mathrm{Alt}(7) \times \mathrm{Alt}(9)$, and the elementary bound $w_k / W_k \le 16/k$ for $5 \le k \le 1500$.
- Exact simulation of the true-stage $\liminf$ construction (Lemma 3) on deceptive $\Sigma_2^0$ cuts for $r \in \{0, 1, 1/3, 1/\sqrt{2}, \pi - 3\}$.
- Exact `Fraction` / integer-exponentiation steer-and-hold density tracking (Lemma 4) for both $W = C_p \hat{\wr} \mathbb{Z}_p$ ($p = 2, 3$, verifying simultaneous $\mathcal{D}$- and $\mathcal{W}$-dimensions and subgroup closure of $(U_R)_4$) and $G = \prod_{k \ge 1} \mathrm{Alt}(2k+3)$.

---


## Formal Verification, Scope, and Reproduction

- **Formal proof (`Solution.lean`):** Machine-checked Lean 4 / Mathlib formalization (`artifacts/s66lem-nies-problem-16-finitely-generated-profinite-hausdorff-dim/Solution.lean`, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`).
- **Scope and limitations:** Every formalized theorem in `Solution.lean` is checked without `sorry`, `admit`, or custom axioms; any surrounding context or numerical checks are documented above and in `verify.py`.
- **Reproduction:** Run `python tools/lean_check.py submissions/solutions/ARXM-30160/artifacts/s66lem-nies-problem-16-finitely-generated-profinite-hausdorff-dim/Solution.lean` (and `python -O -W error submissions/solutions/ARXM-30160/artifacts/s66lem-nies-problem-16-finitely-generated-profinite-hausdorff-dim/verify.py`).

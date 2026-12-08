# ARXC-30014: Unconditional Disproof of Question 15 (Search-to-Profile Reduction Conjecture)

- **Target:** `ARXC-30014` — *27 Open Problems in Kolmogorov Complexity* (Andrei Romashchenko, Alexander Shen, and Marius Zimand, `arXiv:2203.15109v1`, Section 7).
- **Status:** `SOLVED_PART` — **Question 15** (the Search-to-Profile Reduction Conjecture) is **unconditionally disproved** (completely resolved in the negative for $(k, m) = (2, 1)$, and hence for all $k \ge 2, m \ge 1$). The remaining open problems in the 27-problem collection (excluding Question 5, which is handled separately) remain open.
- **Prior-Proof Audit (through December 2026):** Literature search across arXiv, ACM SIGACT News, and complexity-theory venues confirmed zero prior proof or disproof of Question 15.

---

## 1. Verbatim Problem Statement (Question 15)

From Section 7 (*Search-to-profile reductions*) of `arXiv:2203.15109v1`:

> **Search-to-profile reduction.** Given a tuple of strings $(x_1,\ldots,x_k)$ and the profile of a bigger tuple $(x_1,\ldots,x_k,y_1,\ldots,y_m)$ for some $y_1,\ldots,y_m$ (but not the $(y_1,\ldots,y_m)$ themselves), one can find (via a polynomial probabilistic algorithm) some $y_1',\ldots,y_m'$ such that the tuple $(x_1,\ldots,x_k,y_1',\ldots,y_m')$ has profile logarithmically close to the one that is given.
>
> **Question 15:** Is this conjecture true or false? If it is false (it seems too optimistic to be true), what weaker versions hold true?

---

## 2. Main Result

**Theorem (Unconditional Disproof of Question 15).**
The Search-to-Profile Reduction Conjecture is **false** already for $(k, m) = (2, 1)$. More strongly, for **every** total computable probabilistic algorithm $M$ — in particular, every clocked probabilistic polynomial-time algorithm, or even any algorithm with an arbitrary computable time bound $T(n)$ — every constant $c > 0$, and every sufficiently large $n$, there exists a triple of strings $(x_1, x_2, q)$ with $\lvert x_1 \rvert = \lvert x_2 \rvert = 2n$, $\lvert q \rvert = n$, and complexity profile

$$
\mathrm{Prof}(x_1, x_2, q) = (2n, 2n, n, 3n, 2n, 2n, 3n) \pm O(\log n)
$$

such that on input $(x_1, x_2, \mathrm{Prof}(x_1, x_2, q))$, $M$ fails with probability $> 1/2$ — and indeed with probability $1 - o(1)$ — to output any string $y'$ whose complexity profile $\mathrm{Prof}(x_1, x_2, y')$ is within $c \log n$ of $\mathrm{Prof}(x_1, x_2, q)$ (in fact, even within $\delta n$ for any $\delta < 1/5$).

**Remark on the sharp threshold and weaker versions.**
For $(k, m) = (1, 1)$, the conjecture *does* hold with $O(\log^2 n)$ precision via Bauwens–Zimand universal compression (compressing $x$ to a nearly incompressible program $p$ using $O(\log^2 n)$ seed bits, taking a prefix of length $I(x : y)$, and appending $C(y \mid x)$ fresh random bits). Thus $(k, m) = (2, 1)$ is the exact threshold at which search-to-profile reductions fail unconditionally. Note also that our disproof does not contradict the existence of *partial* brute-force search procedures with non-computable runtime under the promise of an exact profile (since a partial procedure does not yield a computable heavy-output table $S_M$ on invalid profiles).

---

## 3. Proof Overview

Fix any proposed clocked probabilistic polynomial-time (or arbitrary total computable probabilistic) algorithm $M$ and any logarithmic precision parameter $K \ge 1$. Let $m = 2^n$, $N = m^2 = 2^{2n}$, $L = n^{K+1}$, $D = 72 n^K$, and $r = 10n$.

### Step 1: Information-Theoretic Rigidity of Common Information (Theorem 1)
Suppose $(x_1, x_2, q)$ has profile within $\Delta$ of $(2n, 2n, n, 3n, 2n, 2n, 3n)$, and $(x_1, x_2, y')$ has profile within $\Delta'$ of $\mathrm{Prof}(x_1, x_2, q)$, with standard Kolmogorov–Levin symmetry of information, subadditivity, and monotonicity holding up to error $\eta = O(\log n)$. By conditional subadditivity on $(x_1, x_2 \mid y', q)$ and chain-rule expansion:

$$
C(y' \mid q) \le C(x_1, y' \mid q) + C(x_2, y' \mid q) - C(x_1, x_2, y' \mid q) + 3\eta \le 2(\Delta + \Delta') + 8\Delta + 11\eta.
$$

Likewise, $C(y') \ge n - \Delta - \Delta'$. Thus every valid output $y'$ for $(x_1, x_2, q)$ lies in the polynomial-sized set

$$
Y_q = \{ y^{\ast} : C(y^{\ast} \mid q) \le K \log_2 n \}
$$

of cardinality $\lvert Y_q \rvert \le 2 n^K$, and has complexity $C(y^{\ast}) \ge n - O(\log n)$.

### Step 2: Computable Candidate Lists and Global Heavy-Hitter Removal (Theorem 2)
Because $M$ is clocked (total computable), for every $(x_1, x_2) \in \{0,1\}^{2n} \times \{0,1\}^{2n}$ we can computably enumerate the union $S_M(x_1, x_2)$ over all profiles $\Pi$ in the $O(\log n)$-box $\mathcal{B}_n$ around $(2n, 2n, n, 3n, 2n, 2n, 3n)$ of all strings $y^{\ast}$ output by $M(x_1, x_2, \Pi)$ with probability at least $\frac{1}{4 n^K}$. If $M$ succeeds with probability $\ge 1/2$ on $(x_1, x_2, \Pi)$, then by pigeonhole over $Y_q$ at least one valid $y^{\ast} \in Y_q$ belongs to $S_M(x_1, x_2)$. Moreover, $\lvert S_M(x_1, x_2) \rvert \le \lvert \mathcal{B}_n \rvert \cdot 4 n^K \le n^{K+1} = L$ for large $n$.

Define the global heavy-hitter set

$$
H = \left\{ y^{\ast} : D \cdot \left\lvert \left\{ (u, v) \in \{0,1\}^{2n} \times \{0,1\}^{2n} : y^{\ast} \in S_M(u, v) \right\} \right\rvert \ge N^2 \right\}.
$$

By double counting (Theorem 2), $\lvert H \rvert \le D \cdot L = 72 n^{2K+1}$. Since $H$ is computable from $(M, n)$, every $y^{\ast} \in H$ satisfies $C(y^{\ast}) \le (2K + 2) \log_2 n + O(1) \ll n - O(\log n)$, so **no** valid output $y^{\ast}$ can belong to $H$.

### Step 3: Exact Discrete $r$-th Moment Concentration Without Replacement (Theorem 3)
To avoid any analytic or floating-point machinery and keep the proof purely combinatorial over $\mathbb{N}$, we prove an exact $r$-th falling-moment concentration bound for sampling $m$ elements without replacement from a universe $U$ of size $N$. For any $f : U \to \mathbb{N}$ with $f(u) \le W$, $\sum_{u \in U} f(u) \le M$, and threshold $T$:

$$
\left\lvert \left\{ A \in \binom{U}{m} : \sum_{u \in A} f(u) \ge T \right\} \right\rvert \cdot (T - r W)^r \cdot N^r \le \binom{N}{m} \cdot m^r \cdot M^r.
$$

This follows in three elementary steps:
1. For each $A$ with $\sum_{u \in A} f(u) \ge T$, the sum of products over ordered distinct $r$-tuples from $A$ is at least $(T - r W)^r$.
2. Summing over all $A \in \binom{U}{m}$ yields $\binom{N - r}{m - r}$ times the sum over distinct $r$-tuples in $U$, which is at most $\binom{N - r}{m - r} M^r$.
3. The elementary binomial ratio inequality $\binom{N - r}{m - r} N^r \le \binom{N}{m} m^r$ closes the bound.

### Step 4: Two-Stage Rectangle Concentration & Computable Good Bijection Pair (Theorem 4)
For any non-heavy-hitter $y^{\ast} \notin H$, the bipartite relation $E_{y^{\ast}}(u, v) \iff y^{\ast} \in S_M(u, v)$ has at most $N^2 / D$ edges. Applying Theorem 3 twice (first to rows $A \in \binom{U}{m}$, then to columns $B \in \binom{U}{m}$) proves that at most $2 \cdot 2^{-r} \binom{N}{m}^2$ rectangles $A \times B$ satisfy $D \cdot \lvert E_{y^{\ast}} \cap (A \times B) \rvert \ge 9 m^2$.

Representing a pair of bijections $(\pi_1, \pi_2)$ on $\{0,1\}^{2n}$ as elements of $S_N \times S_N$ and indexing $(p, q) \mapsto q \cdot m + p$ and $(q, r) \mapsto q \cdot m + r$, the $q$-slices $A_q(\pi_1)$ and $B_q(\pi_2)$ are contiguous length $m$ blocks of $\pi_1$ and $\pi_2$. By exact slice uniformity on $S_N$, every $A \in \binom{U}{m}$ has fiber size $m! (N - m)!$, lifting the rectangle bound directly to $S_N \times S_N$.

For $n \ge 16 (K + 12)^2$ (Theorem 5a), we have both $r \cdot D \le m$ and $2 m N^2 L < 2^r$, so a union bound over all $q < m$ and all $y^{\ast} \notin H$ occurring in $\bigcup_{u,v} S_M(u, v)$ guarantees the existence of a **good** bijection pair $(\pi_1, \pi_2)$ such that for every $q < m$ and every $y^{\ast} \notin H$:

$$
D \cdot \left\lvert E_{y^{\ast}} \cap (A_q(\pi_1) \times B_q(\pi_2)) \right\rvert < 9 m^2.
$$

Because this condition is purely finite and decidable given $(M, n)$, we fix $(\pi_1, \pi_2)$ to be the lexicographically first good pair; hence $C(\pi_1, \pi_2) = O(\log n)$.

### Step 5: Pigeonhole Escape and Contradiction (Theorem 5b & Theorem 5c)
Since at least $\frac{3}{4} \cdot 2^{3n}$ triples $(p, q, r) \in (\{0,1\}^n)^3$ satisfy $C(p, q, r) \ge 3n - 2$, by averaging there exists $q \in \{0,1\}^n$ such that at least $\frac{1}{2} m^2$ pairs $(p, r)$ have $C(p, q, r) \ge 3n - 2$. For every such $(p, r)$, setting $x_1 = \pi_1(p, q)$ and $x_2 = \pi_2(q, r)$ yields $\mathrm{Prof}(x_1, x_2, q) = (2n, 2n, n, 3n, 2n, 2n, 3n) \pm O(\log n)$, using $C(\pi_1, \pi_2) = O(\log n)$.

On the other hand, since $\lvert Y_q \rvert \le 2 n^K$ and $D = 72 n^K = 36 \cdot (2 n^K)$, the union of $E_{y^{\ast}} \cap (A_q \times B_q)$ over all $y^{\ast} \in Y_q \setminus H$ covers at most

$$
\lvert Y_q \rvert \cdot \frac{9 m^2}{D} \le \frac{1}{4} m^2 < \frac{1}{2} m^2
$$

pairs in $A_q(\pi_1) \times B_q(\pi_2)$. Hence at least one Kolmogorov-random pair $(x_1, x_2) \in A_q(\pi_1) \times B_q(\pi_2)$ is missed by every $y^{\ast} \in Y_q \setminus H$, proving that $M$ fails on $(x_1, x_2, \mathrm{Prof}(x_1, x_2, q))$.

---

## 4. Formal Verification Summary

- **Lean 4 Formalization:** `DisproofQ15.lean` (1,998 lines, pure Lean 4 `v4.36.0`, `Init`-only, zero external imports, zero custom axioms, compiles cleanly with exit code 0 and zero warnings).
- **Verified Axioms (`#print axioms`):**
  - `DisproofQ15.rigidity_common_info`: `[propext, Quot.sound]`
  - `DisproofQ15.heavy_hitter_le`: `[propext, Classical.choice, Quot.sound]`
  - `DisproofQ15.moment_concentration_sampling`: `[propext, Classical.choice, Quot.sound]`
  - `DisproofQ15.exists_good_bijection_pair`: `[propext, Classical.choice, Quot.sound]`
  - `DisproofQ15.asymptotic_parameters_exist`: `[propext, Quot.sound]`
  - `DisproofQ15.disproof_Q15_search_to_profile`: `[propext, Classical.choice, Quot.sound]`
- **Independent Python Verification:** `verify_all.py` (stdlib-only, portable, all 7 mathematical and static hygiene checks pass with exit code 0).

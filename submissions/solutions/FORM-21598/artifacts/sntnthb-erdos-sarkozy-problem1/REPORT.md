# Technical Report: Resolution of Problem 1 of Erdős and Sárközy (1993)

## 1. Source Paper and Verbatim Problem Statement

- **Reference:** P. Erdős and A. Sárközy, *"Some solved and unsolved problems in combinatorial number theory, II"*, *Colloquium Mathematicum*, Vol. LXV (1993), Fasc. 2, pp. 201–211.
- **Open-access source:** IMPAN archive (`paper.pdf` in this directory).

### Verbatim Statement of Problem 1 (p. 203)

> **Problem 1.** Denote the area of the triangle $PQR$ by $A(P, Q, R)$, and denote the distance from the real number $x$ to the closest integer by $\|x\|$ so that $\|x\| = \min(x - [x], [x] + 1 - x)$. Does there exist a positive number $\varepsilon$ and an infinite sequence of points $P_1, P_2, \dots$ in the plane so that $\|A(P_i, P_j, P_k)\| > \varepsilon$ for all $(1 \le)\ i < j < k$? Moreover, for $\varepsilon > 0$ and $N \to \infty$, estimate the maximal number $t = t(\varepsilon, N)$ of points $P_1, \dots, P_t$ in a circle of radius $N$ with the property that $\|A(P_i, P_j, P_k)\| > \varepsilon$ for all $1 \le i < j < k \le t$. Note that this problem is closely related to a problem of Heilbronn; see [29] and [30].

---

## 2. Literature Audit Through December 2026

A systematic literature audit of all 20 problems in Erdős–Sárközy (1993) through December 2026 established the following status for notable resolved vs. unresolved problems:

- **Already resolved in the literature (skipped):**
  - **Problem 8** (monochromatic $a_1 + a_2 = f(x)$ for polynomials $f$ with $2 \mid f(x)$): resolved by Khalfalah and Szemerédi (2006).
  - **Problem 9** (2-partition monochromatic products with lower asymptotic density $< \varepsilon$): resolved in November 2026 by J. M. Campbell (arXiv:2611.01480).
  - **Problem 13* ($\lim_{x\to\infty} F(2k+1, x)/x = 1$ for $k \ge 2$): disproved by T. Tao (On product representations of squares*, 2024).
  - **Problem 14* ($x + \omega(x) = n$ has $\ge 3$ solutions infinitely often): resolved in Erdős, Pomerance, and Sárközy, On locally repeated values of certain arithmetic functions, IV* (1997), showing the number of solutions is unbounded.
  - **Problem 19** ($F_k(n) = G_k(n)$ for $k$-coprime-free subsets): disproved by Ahlswede and Khachatrian (1994).
- **Problem 1 (Triangle areas far from integers):**
  - **Status prior to this work:** **Genuinely open through December 2026.** Web and arXiv searches across Erdős problem lists, discrete geometry, Heilbronn's triangle problem, and citations of Erdős–Sárközy (1993) found zero prior proofs or disproofs of Problem 1.

---

## 3. Complete Mathematical Resolution of Problem 1

### Theorem 1 (Affirmative and Sharp Resolution of Part 1)

For every real (in particular, rational) $\varepsilon$ with $0 < \varepsilon < \frac{1}{2}$, there exists an explicit infinite sequence of rational points $P_0, P_1, P_2, \dots \in \mathbb{Q}^2 \subset \mathbb{R}^2$ such that
$$\|A(P_i, P_j, P_k)\| > \varepsilon \qquad \text{for all } 0 \le i < j < k.$$
Moreover, the threshold $\frac{1}{2}$ is **sharp**: since $\|x\| \le \frac{1}{2}$ for every $x \in \mathbb{R}$, no triple of points in the plane satisfies $\|A(P, Q, R)\| > \frac{1}{2}$.

#### Proof

Let $M \ge 3$ be any odd integer, and define the explicit sequence of points on the hyperbola $x y = 1/M$:
$$P_k = \left(M^k,\ M^{-(k+1)}\right), \qquad k = 0, 1, 2, \dots$$
Fix any indices $0 \le i < j < k$, and set $u = j - i \ge 1$ and $v = k - j \ge 1$. Write $A = M^{u-1} \ge 1$ and $B = M^{v-1} \ge 1$, so $M^u = M A$ and $M^v = M B$.

Computing twice the signed area of triangle $P_i P_j P_k$:
$$2 S(P_i, P_j, P_k) = (M^j - M^i)(M^{-k-1} - M^{-i-1}) - (M^k - M^i)(M^{-j-1} - M^{-i-1}).$$
Factoring $M^i$ from the $x$-differences and $M^{-(i+u+v+1)}$ from the $y$-differences cancels $M^i$ completely and yields the exact polynomial identity
$$2 S(P_i, P_j, P_k) = \frac{(M A - 1)(1 - M^2 A B) - (M^2 A B - 1)(M B - M^2 A B)}{M^3 A B} = K + \frac{E}{D},$$
where:
- $K = M A B - A - B = M^{u+v-1} - M^{u-1} - M^{v-1}$,
- $E = M A + M B - 1 = M^u + M^v - 1$,
- $D = M^3 A B = M^{u+v+1}$.

We verify three elementary properties:
1. *Positivity and oddness of $K$: Since $M \ge 3$ and $A, B \ge 1$, we have $M A B \ge 3 A B \ge 1 + A + B$, so $K \ge 1$. Since $M$ is odd, $A$, $B$, and $M A B$ are all odd, so $K = M A B - A - B$ is an *odd positive integer**. Write $K = 2m + 1$ with $m \in \mathbb{Z}_{\ge 0}$.
2. **Positivity and sharp upper bound on $E / D$:** Clearly $E \ge 3 + 3 - 1 = 5 > 0$, so $2 S(P_i, P_j, P_k) > 0$ and $A(P_i, P_j, P_k) = S(P_i, P_j, P_k)$. Furthermore, writing $A = a + 1$ and $B = b + 1$ ($a, b \ge 0$),
   $$(2M - 1) A B - (M A + M B - 1) = M a b + (M - 1)(a b + a + b) \ge 0,$$
   so
   $$0 < \frac{E}{D} = \frac{M A + M B - 1}{M^3 A B} \le \frac{2M - 1}{M^3} < \frac{2}{M^2},$$
   with equality at $u = v = 1$ ($A = B = 1$).
3. **Distance to the nearest integer:** Dividing by $2$,
   $$m + \frac{1}{2} < A(P_i, P_j, P_k) = m + \frac{1}{2} + \frac{E}{2D} \le m + \frac{1}{2} + \frac{2M - 1}{2M^3} < m + 1.$$
   Therefore $[A(P_i, P_j, P_k)] = m$, and
   $$\|A(P_i, P_j, P_k)\| = (m + 1) - A(P_i, P_j, P_k) = \frac{1}{2} - \frac{E}{2D} \ge \frac{1}{2} - \frac{2M - 1}{2M^3} > \frac{1}{2} - \frac{1}{M^2}.$$

Given any $\varepsilon < \frac{1}{2}$, choosing an odd integer $M \ge 3$ large enough that $\frac{2M - 1}{2M^3} < \frac{1}{2} - \varepsilon$ (for rational $\varepsilon = p/q < 1/2$, the explicit choice $M = 2q + 3$ suffices) ensures $\|A(P_i, P_j, P_k)\| > \varepsilon$ for all $0 \le i < j < k$. $\square$

---

### Theorem 2 (Quantitative Lower Bound on $t(\varepsilon, N)$)

Let $M \ge 3$ be an odd integer and let $r \ge 0$ be an integer. Define the $2r + 1$ points
$$Q_0 = (0, 0), \qquad Q_{k+1} = \left(M^{k-r},\ M^{r-k-1}\right) \quad (0 \le k < 2r).$$
Then:
1. Every point $Q_i$ lies inside the circle of radius $M^r$: $x_i^2 + y_i^2 \le M^{2r}$.
2. For all $0 \le i < j < k \le 2r$,
   $$\|A(Q_i, Q_j, Q_k)\| \ge \frac{1}{2} - \frac{2M - 1}{2M^3}.$$

In particular, for every $\varepsilon \in (0, 1/2)$ and $N \ge 1$, letting $M \ge 3$ be the least odd integer satisfying $\frac{2M - 1}{2M^3} < \frac{1}{2} - \varepsilon$,
$$t(\varepsilon, N) \ge 2 \lfloor \log_M N \rfloor + 1.$$

#### Proof Sketch

- **Disk containment:** For $Q_0 = (0, 0)$, $0 \le M^{2r}$. For $0 \le k \le 2r - 1$, both coordinates satisfy $M^{k-r} \le M^{r-1}$ and $M^{r-k-1} \le M^{r-1}$, so
  $$x_{k+1}^2 + y_{k+1}^2 \le 2 M^{2r-2} < M^2 M^{2r-2} = M^{2r} \qquad (M \ge 3).$$
- **Area bound for $1 \le i < j < k$:** The diagonal linear map $(x, y) \mapsto (M^{-r} x, M^r y)$ has determinant $1$, so $A(Q_{a+1}, Q_{b+1}, Q_{c+1}) = A(P_a, P_b, P_c)$, and Theorem 1 applies verbatim.
- **Area bound for $0 = i < j < k$:** Writing $j = b + 1$, $k = c + 1$, $d = c - b \ge 1$,
  $$2 S(Q_0, Q_{b+1}, Q_{c+1}) = M^{-(d+1)} - M^{d-1},$$
  so $A(Q_0, Q_{b+1}, Q_{c+1}) = \frac{M^{d-1}}{2} - \frac{1}{2 M^{d+1}}$. Since $M^{d-1}$ is odd and $\frac{1}{2 M^{d+1}} \le \frac{1}{2 M^2} < \frac{2M - 1}{2 M^3}$, we obtain $\|A(Q_0, Q_{b+1}, Q_{c+1})\| = \frac{1}{2} - \frac{1}{2 M^{d+1}} > \frac{1}{2} - \frac{2M - 1}{2 M^3}$. $\square$

---

### Theorem 3 (Quantitative Upper Bound on $t(\varepsilon, N)$)

Let $N \ge 0$, $\varepsilon > 0$, and $t \ge 3$. For any $t$ points $P_1, \dots, P_t$ in the circle of radius $N$ ($x_i^2 + y_i^2 \le N^2$) such that $\|A(P_i, P_j, P_k)\| > \varepsilon$ for all $1 \le i < j < k \le t$, we have
$$(t - 2)\,\varepsilon < 4 N^2, \qquad \text{i.e.,} \qquad t(\varepsilon, N) < \frac{4 N^2}{\varepsilon} + 2.$$

#### Proof Sketch

From $x_i^2 + y_i^2 \le N^2$ we have $x_i, y_i \in [-N, N]$. Sorting the points by non-decreasing $x$-coordinate gives $x'_1 \le x'_2 \le \dots \le x'_t$. Since
$$\sum_{i=1}^{t-2} (x'_{i+2} - x'_i) = (x'_t + x'_{t-1}) - (x'_2 + x'_1) \le 4 N,$$
pigeonhole yields an index $i$ with $(t - 2)(x'_{i+2} - x'_i) \le 4 N$. For the three corresponding points $P_a, P_b, P_c$ with $x_a \le x_b \le x_c$ and $y_a, y_b, y_c \in [-N, N]$, the identity
$$(x_b - x_a)(y_c - y_a) - (x_c - x_a)(y_b - y_a) = (x_b - x_a)(y_c - y_b) - (x_c - x_b)(y_b - y_a)$$
gives $2 A(P_a, P_b, P_c) \le (x_b - x_a)(2N) + (x_c - x_b)(2N) = 2 N (x_c - x_a)$, hence
$$\varepsilon < \|A(P_a, P_b, P_c)\| \le A(P_a, P_b, P_c) \le (x_c - x_a) N.$$
Multiplying by $t - 2$ yields $(t - 2)\varepsilon < 4 N^2$. $\square$

(Remark: Combining the reduction $\|A\| \le A$ and rescaling the disk of radius $N$ to the unit disk with the Cohen–Pohoata–Zakharov (2023) upper bound $\Delta(t) \ll t^{-7/6 - c}$ for Heilbronn's triangle problem immediately yields the sharper asymptotic upper bound $t(\varepsilon, N) \ll (N^2 / \varepsilon)^{6/7 - c'}$. Closing the remaining gap between $\Omega(\log N)$ and $O(N^{12/7 - 2c'})$ for $t(\varepsilon, N)$ remains an interesting open question.)

---

## 4. Lean 4 Formalization and Independent Verification

- **File:** `ErdosSarkozyProblem1.lean` (1,427 lines, pure Lean 4 `v4.36.0`, `Init`-only, zero external imports).
- **Compilation:** `elan run leanprover/lean4:v4.36.0 lean ErdosSarkozyProblem1.lean` exits with code `0` and `0` warnings.
- **Formalized Main Theorems and Axiom Checks:**
  - `ErdosSarkozyProblem1.problem1_infinite_sequence_exists`: `[propext, Classical.choice, Quot.sound]`
  - `ErdosSarkozyProblem1.problem1_sharpness`: `[propext, Classical.choice, Quot.sound]`
  - `ErdosSarkozyProblem1.problem1_disk_lower_bound`: `[propext, Classical.choice, Quot.sound]`
  - `ErdosSarkozyProblem1.problem1_disk_upper_bound`: `[propext, Classical.choice, Quot.sound]`
- **Independent Python Verification:** `verify_all.py` (stdlib-only, exact `fractions.Fraction` arithmetic) verifies:
  - 816 triples each for $M \in \{3, 5, 7, 9, 11\}$ confirming the exact identity $2 A(P_i, P_j, P_k) = K + E/D$ and exact attainment $\min \|A\| = \frac{1}{2} - \frac{2M-1}{2M^3}$.
  - All finite disk configurations $M \in \{3, 5, 7\}$, $r \in \{1, \dots, 5\}$ (radius containment and distance-to-integer lower bound).
  - The explicit $M(\varepsilon) = 2q + 3$ selector up to $\varepsilon = 999/2000$.
  - The upper bound $(t - 2) \min \|A\| \le 4 N^2$ on sample disk configurations.
  - Exits with code `0` (`ALL VERIFICATIONS PASSED.`).

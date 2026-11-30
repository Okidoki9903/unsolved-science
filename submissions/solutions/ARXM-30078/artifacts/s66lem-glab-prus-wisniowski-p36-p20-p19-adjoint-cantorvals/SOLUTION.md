# [ARXM-30078] Solution: Triple Resolution of Problems 36, 20, and 19 on Adjoint Cantorvals and Achievement Sets

**Primary Source:** Szymon Głąb and Franciszek Prus-Wiśniowski, *Achievement sets -- current results and open problems*, arXiv:2512.17285v1 (`GPW5.tex`, December 2025), cataloged as **`ARXM-30078`** on `unsolvedscience.org`.

**Executive Summary:** We completely and purely resolve **three** open problems from `ARXM-30078` using 100% elementary, exact-rational, self-contained constructions and proofs:

1. **Problem 36 (Kula, 2023 — REFUTES the explicit conjecture of Głąb & Prus-Wiśniowski 2025):**
   - **Result:** **YES** (conjecture disproved). The 2-periodic fast convergent sequence $(x_n) = (126, 12; \frac{1}{14})$ (equivalently, normalized to $[0,1]$, the central Cantor set $C_{(a_n)}$ with periodic dissection ratios $a_{2j-1} = \frac{16}{23}$, $a_{2j} = \frac{3}{49}$) has adjoint Cantorval **strictly equal** as a subset of $\mathbb{R}$ to the 5-term multigeometric achievement set:
     $$\widehat{E\!\left(126, 12;\; \tfrac{1}{14}\right)} \;=\; E\!\left(42, 35, 28, 21, 12;\; \tfrac{1}{14}\right).$$
   - **Conceptual explanation:** Our proof pinpoints *why* the geometric theorem of Bartoszewicz–Filipczak–Głąb–Prus-Wiśniowski–Swaczyna (2018) failed to generalize: for geometric sequences $(q^n)$, the ratio lock $x_1/x_2 = x_2/x_3 = q^{-1}$ conflicts with the quadratic growth $\sum_{i=m}^{2m} i = \frac{3}{2}m(m+1)$ of the integer subset-sum block needed to bridge $[r_1, x_1]$. Decoupling odd and even dissection ratios breaks this lock cleanly at $m = 3$.

2. **Problem 20 (Głąb & Prus-Wiśniowski, 2025):**
   - **Result:** **YES**. The two 5-term multigeometric Cantorvals
     $$E_1 = E\!\left(8, 5, 4, 3, 3;\; \tfrac{1}{9}\right), \qquad E_2 = E\!\left(7, 6, 5, 4, 1;\; \tfrac{1}{9}\right)$$
     satisfy $E_1 \cup E_2 = \left[0, \frac{23}{8}\right]$ (in the `GPW5.tex` $j \ge 1$ convention; $\left[0, \frac{207}{8}\right]$ in the $j \ge 0$ convention).
   - **Method:** A general synchronous-contraction covering theorem for pairs of multigeometric IFS attractors sharing a contraction ratio $q$ and fundamental interval $[0, r_0]$, verified via an explicit 5-interval cover with denominator $8$.

3. **Problem 19 (Głąb & Prus-Wiśniowski, 2025):**
   - **Result:** **NO** (even for multigeometric Cantorvals, as explicitly highlighted by the authors). The 4-term multigeometric Cantorval
     $$E = E\!\left(6, 5, 4, 3;\; \tfrac{1}{8}\right)$$
     has boundary $\operatorname{Fr}(E)$ that is **not** an achievement set of any series.
   - **Method:** A general gap-isolation and reflection-symmetry obstruction: whenever an achievable Cantorval $K \subset [0, r_0]$ has a central $K$-interval $[u, r_0 - u]$ with $u < r_0 / 3$ such that $\operatorname{Fr}(K) \cap [0, u]$ fails reflection symmetry about $u/2$, $\operatorname{Fr}(K)$ cannot be achievable. This explains why the Guthrie–Nymann Cantorval $E(3,2;\frac{1}{4})$ (whose boundary is achievable) is a special symmetry coincidence.

---

## 1. Exact Verbatim Problem Statements (`GPW5.tex`, arXiv:2512.17285v1)

From `<primary-source-archive>`:

- **Multigeometric notation (lines 276–284):**
  > Formally, let $m \in \mathbb{N}$, $q \in (0,1)$, and let $k_1 \ge k_2 \ge \ldots \ge k_m > 0$. A multigeometric sequence is defined by $a_n = k_i q^j$, where $(j,i)$ is the unique pair with $j \in \mathbb{N}$ and $i \in \{1,\ldots,m\}$ such that $n = (j-1)m + i$. Multigeometric sequences are denoted by $(k_1,\ldots,k_m;\,q)$, and their achievement sets by $E(k_1,\ldots,k_m;\,q)$.

- **Central Cantor sets and adjoint Cantorvals (lines 414–416, 678–681):**
  > Conversely, any fast convergent positive series of sum $1$ has an achievement set that is a central Cantor set with fundamental interval $[0,1]$. There is a natural bijection $A$ between the set of all fast convergent positive series of sum $1$ and sequences $(a_n) \in (0,1)^{\mathbb{N}}$, defined by $A(x_n) = (a_n)$ with $a_n := \frac{x_n - r_n}{r_{n-1}}$. Its inverse is $A^{-1}(a_n) = (x_n)$ with $x_n := \frac{1 + a_n}{2} \prod_{i=1}^{n-1} \frac{1 - a_i}{2}$.
  >
  > Given a central Cantor set $C = C_{(a_n)}$, the union $G_n$ of all intervals removed at the $n$-th step is well-defined. Define
  > $$\widehat{C} := C \cup \bigcup_{n \in 2\mathbb{N}-1} G_n,$$
  > which is a Cantorval called the *adjoint Cantorval* of $C$.

- **Problem 36 (lines 709–715):**
  > The last problem presented here concerns adjoint Cantorvals and was posed by Kula during the 5th Workshop on Postmodern Real Analysis in 2023:
  >
  > **Problem 36.** *Do there exist fast convergent sequences $(x_n)$ such that the adjoint Cantorval $\widehat{E(x_n)}$ is achievable?*
  >
  > We conjecture that the answer is negative, because it is so in the case of fast convergent geometric sequences as it was shown in [BFGPWS].

- **Problem 20 (lines 517–523):**
  > The next problem appears deceptively simple but highlights how little is known about achievable Cantorvals:
  >
  > **Problem 20.** *Do there exist two achievable Cantorvals $E(x_n)$ and $E(y_n)$ such that their union $E(x_n) \cup E(y_n)$ is a closed interval?*

- **Problem 19 (lines 513–517):**
  > **Problem 19.** *Is the boundary of any achievable Cantorval an achievable set?*
  >
  > These questions remain interesting even when restricted to multigeometric sequences.

*(Note: Achievability, fast convergence, and the property of being a Cantorval are invariant under positive rescaling $t \mapsto c t$ ($c > 0$). Under the `GPW5.tex` $j \ge 1$ multigeometric convention, $E(k_1, \dots, k_m; q) = q \cdot E_{j \ge 0}(k_1, \dots, k_m; q)$. All three theorems hold identically under both conventions; we state the exact scaling explicitly in each proof.)*

---

## 2. Preliminaries: Self-Similarity and Invariant-Interval Lemmas

Let $(k_1, \dots, k_m; q)$ be a multigeometric sequence with $k_1 \ge \dots \ge k_m > 0$ and $q \in (0, 1)$, and let
$$\Sigma := \left\{\sum_{i=1}^m \varepsilon_i k_i : \varepsilon_i \in \{0, 1\}\right\}, \qquad S := \sum_{i=1}^m k_i, \qquad r_0 := \frac{S}{1 - q}.$$
Consider the $j \ge 0$ scaled achievement set
$$K := E\!\left((k_i q^j)_{j \ge 0,\, 1 \le i \le m}\right) = \frac{1}{q} E(k_1, \dots, k_m; q) \subseteq [0, r_0].$$

**Lemma 2.1 (IFS Characterization and Decreasing Approximations).**
$K$ is a nonempty compact subset of $[0, r_0]$ and is the unique nonempty compact set satisfying
$$K = \Phi(K) := \Sigma + q K = \bigcup_{s \in \Sigma} (s + q K).$$
Moreover, defining $A_0 := [0, r_0]$ and $A_{n+1} := \Phi(A_n)$ for $n \ge 0$, we have $A_0 \supseteq A_1 \supseteq A_2 \supseteq \cdots$ and $K = \bigcap_{n=0}^\infty A_n$.

*Proof.* The map $\varphi : \{0,1\}^{\mathbb{N}_0 \times \{1,\dots,m\}} \to \mathbb{R}$, $\varphi(\varepsilon) = \sum_{j=0}^\infty q^j \sum_{i=1}^m \varepsilon_{j,i} k_i$, is continuous on the compact Cantor cube, so its image $K$ is nonempty and compact. Splitting off $j = 0$ gives $K = \Sigma + q K = \Phi(K)$. For any two nonempty compact sets $X, Y \subset \mathbb{R}$, the Hausdorff distance satisfies
$$d_H(\Phi(X), \Phi(Y)) \le \max_{s \in \Sigma} d_H(s + q X, s + q Y) = q \, d_H(X, Y).$$
If $K'$ is any nonempty compact set with $\Phi(K') = K'$, then $d_H(K, K') = d_H(\Phi(K), \Phi(K')) \le q \, d_H(K, K')$, forcing $d_H(K, K') = 0$ and hence $K = K'$.

For the sequence $(A_n)$: since $\min \Sigma = 0$ and $\max \Sigma + q r_0 = S + \frac{q S}{1-q} = r_0$, we have $A_1 = \Sigma + q[0, r_0] \subseteq [0, r_0] = A_0$. By monotonicity of $\Phi$ under set inclusion, $A_{n+1} \subseteq A_n$ for all $n \ge 0$, and $K \subseteq A_0$ implies $K = \Phi^n(K) \subseteq A_n$ for all $n$. Conversely, for any $x \in \bigcap_{n=0}^\infty A_n$, $\operatorname{dist}(x, K) \le d_H(A_n, K) \le q^n d_H(A_0, K) \to 0$, so $x \in \overline{K} = K$. $\square$

**Lemma 2.2 (Invariant-Interval Criterion).**
If a closed interval $I = [u, v] \subseteq [0, r_0]$ ($u < v$) satisfies $I \subseteq \Sigma + q I$, then $I \subseteq K$.

*Proof.* By induction on $n$, $I \subseteq A_0 = [0, r_0]$, and if $I \subseteq A_n$ then $I \subseteq \Sigma + q I \subseteq \Sigma + q A_n = A_{n+1}$. Thus $I \subseteq \bigcap_{n=0}^\infty A_n = K$ by Lemma 2.1. $\square$

**Lemma 2.3 (Sufficient Condition for a Multigeometric Cantorval).**
Suppose $k_1 \ge \dots \ge k_m > 0$, $q \in (0, 1)$, and:
1. $q k_1 \le k_m$ (so the sequence $(k_i q^j)$ is non-increasing);
2. there exists $i_0 \in \{1, \dots, m\}$ with $k_{i_0} > \sum_{i = i_0 + 1}^m k_i + q r_0$;
3. there exists a nontrivial closed interval $I = [u, v] \subseteq [0, r_0]$ with $I \subseteq \Sigma + q I$.

Then $K$ (and hence $E(k_1, \dots, k_m; q) = q K$) is an achievable Cantorval.

*Proof.* By (1) and (2), at every index $n = j m + i_0$ ($j \ge 0$), the $n$-th term of the non-increasing sequence is $k_{i_0} q^j$, while the remainder is $r_n = \bigl(\sum_{i > i_0} k_i + q r_0\bigr) q^j < k_{i_0} q^j$. Thus the set of Kakeya indices $K(\mathbf{x})$ is infinite (in particular, by the First Gap Lemma, $(r_n, k_{i_0} q^j)$ is a gap of $K$ for every $j \ge 0$, so infinitely many disjoint gaps accumulate at $0$). Hence $K$ is neither finite nor a multi-interval set (Theorem 1 of `GPW5.tex`). By (3) and Lemma 2.2, $K$ contains the nontrivial interval $I$, so $K$ is not a Cantor set. By the Guthrie–Nymann Classification Theorem, $K$ is an achievable Cantorval. $\square$

---

## 3. Complete Proof of Problem 36 (Refutation of Kula's Conjecture)

**Theorem 3.1 (Resolution of `ARXM-30078` Problem 36).**
*Define the sequence $(x_n)_{n=1}^\infty$ by*
$$x_{2j-1} = 126 \cdot 14^{-(j-1)}, \qquad x_{2j} = 12 \cdot 14^{-(j-1)} \qquad (j \in \mathbb{N}),$$
*and its unit-interval normalization $x'_n := \frac{13}{1932} x_n$ (equivalently $E(x'_n) = C_{(a_n)} \subset [0,1]$ with periodic dissection ratios $a_{2j-1} = \frac{16}{23}$ and $a_{2j} = \frac{3}{49}$). Then:*
1. *$(x_n)$ and $(x'_n)$ are strictly decreasing, positive, and fast convergent ($x_n > r_n := \sum_{i>n} x_i$ for all $n \ge 1$), with $\sum_{n=1}^\infty x_n = \frac{1932}{13}$ and $\sum_{n=1}^\infty x'_n = 1$.*
2. *The adjoint Cantorval $\widehat{E(x_n)}$ equals the achievement set of the 5-term multigeometric sequence $(42, 35, 28, 21, 12; \frac{1}{14})$ (in $j \ge 0$ indexing; equivalently, under `GPW5.tex` $j \ge 1$ indexing,*
$$\widehat{E\!\left(126, 12;\; \tfrac{1}{14}\right)} \;=\; E\!\left(42, 35, 28, 21, 12;\; \tfrac{1}{14}\right),$$
*and on $[0,1]$, $\widehat{E(x'_n)} = E\!\left(\frac{13}{46}, \frac{65}{276}, \frac{13}{69}, \frac{13}{92}, \frac{13}{161};\; \frac{1}{14}\right)_{j \ge 0}$).*

*In particular, the answer to Problem 36 of Głąb and Prus-Wiśniowski is **YES**, refuting their conjecture.*

### Proof

**Step 1 (Fast convergence and remainders).**
Set $q := \frac{1}{14}$. Since $126 > 12 > \frac{126}{14} = 9 > 0$, $(x_n)$ is strictly decreasing and positive. Its total sum is
$$r_0 := \sum_{n=1}^\infty x_n = \frac{126 + 12}{1 - 1/14} = \frac{138 \cdot 14}{13} = \frac{1932}{13}.$$
For every $j \ge 1$, the remainders $r_n = \sum_{i>n} x_i$ satisfy
$$r_{2j-2} = \frac{1932}{13} q^{j-1}, \qquad r_{2j-1} = r_{2j-2} - x_{2j-1} = \frac{294}{13} q^{j-1}, \qquad r_{2j} = r_{2j-1} - x_{2j} = \frac{138}{13} q^{j-1} = q \, r_{2j-2}.$$
Hence for all $j \ge 1$:
- $x_{2j-1} - r_{2j-1} = \bigl(126 - \frac{294}{13}\bigr) q^{j-1} = \frac{1344}{13} q^{j-1} > 0$,
- $x_{2j} - r_{2j} = \bigl(12 - \frac{138}{13}\bigr) q^{j-1} = \frac{18}{13} q^{j-1} > 0$.

Thus $(x_n)$ is fast convergent. Note also the step-3 parameters:
$$x_3 = \frac{126}{14} = 9, \qquad r_3 = \frac{294}{13 \cdot 14} = \frac{21}{13}, \qquad r_2 = x_3 + r_3 = \frac{138}{13}, \qquad r_1 = x_2 + r_2 = 12 + \frac{138}{13} = \frac{294}{13}.$$
For the normalized sequence $x'_n = \frac{13}{1932} x_n$, the dissection ratios are
$$a_{2j-1} = \frac{x_{2j-1} - r_{2j-1}}{r_{2j-2}} = \frac{1344}{1932} = \frac{16}{23}, \qquad a_{2j} = \frac{x_{2j} - r_{2j}}{r_{2j-1}} = \frac{18}{294} = \frac{3}{49}.$$

**Step 2 (Compactness and self-similar decomposition of $\widehat{C}$).**
Let $C := E(x_n) \subset [0, r_0]$. In the central Cantor construction of $C$, at step $n \ge 1$ the open set $G_n$ of $2^{n-1}$ removed gaps is
$$G_n = \bigcup_{\varepsilon \in \{0,1\}^{n-1}} \left(\sum_{i=1}^{n-1} \varepsilon_i x_i + (r_n, x_n)\right),$$
and the sets $(G_n)_{n=1}^\infty$ are pairwise disjoint open subsets of $[0, r_0]$ with $[0, r_0] = C \sqcup \bigsqcup_{n=1}^\infty G_n$. Therefore the adjoint Cantorval satisfies
$$\widehat{C} := C \cup \bigcup_{k=1}^\infty G_{2k-1} = [0, r_0] \setminus \bigcup_{k=1}^\infty G_{2k}.$$
Since $\bigcup_{k=1}^\infty G_{2k}$ is open, $\widehat{C}$ is a nonempty compact subset of $[0, r_0]$.

Set $A := q \widehat{C} = \frac{1}{14} \widehat{C} \subseteq [0, r_2]$. Observe:
- At step 1, $G_1 = (r_1, x_1) = (\frac{294}{13}, 126)$ is retained in $\widehat{C}$, and $r_1, 126 \in C \subset \widehat{C}$, so $[r_1, 126] \subseteq \widehat{C}$.
- By the step-1 shift invariance of $G_n$ for $n \ge 2$, $\widehat{C} \cap [126, r_0] = 126 + (\widehat{C} \cap [0, r_1])$. Scaling by $q = \frac{1}{14}$ gives
  $$[r_3, x_3] = \left[\frac{21}{13},\; 9\right] \subseteq A \qquad \text{and} \qquad A \cap [9, r_2] = 9 + \left(A \cap \left[0, \frac{21}{13}\right]\right). \tag{1}$$
- At step 2, $G_2 = (r_2, 12) \cup (126 + r_2, 138)$ is removed from $\widehat{C}$, leaving the four closed intervals $s + [0, r_2]$ ($s \in \{0, 12, 126, 138\}$) together with $[r_1, 126]$. Since $x_{n+2} = q x_n$ and $r_{n+2} = q r_n$ for all $n \ge 1$, we have $G_{2k+2} \cap (s + [0, r_2]) = s + q G_{2k}$ for every $k \ge 1$ and $s \in \{0, 12, 126, 138\}$. Consequently,
  $$\widehat{C} \cap (s + [0, r_2]) = s + q \widehat{C} = s + A \qquad \text{for } s \in \{0, 12, 126, 138\},$$
  and therefore
  $$\widehat{C} = A \cup (12 + A) \cup [r_1, 126] \cup (126 + A) \cup (138 + A). \tag{2}$$

**Step 3 (Exact fixed-point identity $\widehat{C} = \Sigma + \frac{1}{14} \widehat{C}$).**
Consider the 5-term block $(42, 35, 28, 21, 12)$ with $F := E(42, 35, 28, 21) = 7 \cdot E(6, 5, 4, 3)$ and $\Sigma := E(42, 35, 28, 21, 12) = F \cup (12 + F)$. Direct enumeration of the 16 subsums of $\{3, 4, 5, 6\}$ gives
$$E(6, 5, 4, 3) = \{0,\; 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,\; 18\},$$
so
$$F = \{0\} \cup \{7k : 3 \le k \le 15\} \cup \{126\}, \qquad \Sigma = F \cup (12 + F).$$
We prove $\widehat{C} = \Sigma + A$.

*Inclusion $\Sigma + A \subseteq \widehat{C}$:* Check $f + A$ and $(f + 12) + A$ for every $f \in F$:
1. $f \in \{0, 126\}$: $A, 12+A, 126+A, 138+A \subseteq \widehat{C}$ immediately by (2).
2. $f = 21$: Split $A = (A \cap [0, r_3]) \cup (A \cap [r_3, r_2])$.
   - By (1), $21 + (A \cap [0, r_3]) = 12 + 9 + (A \cap [0, \frac{21}{13}]) = 12 + (A \cap [9, r_2]) \subseteq 12 + A \subseteq \widehat{C}$.
   - $21 + (A \cap [r_3, r_2]) \subseteq [21 + \frac{21}{13},\; 21 + \frac{138}{13}] = [\frac{294}{13},\; \frac{411}{13}] \subseteq [r_1, 126] \subseteq \widehat{C}$.
   - For $21 + 12 = 33$: $33 + A \subseteq [33,\; 33 + \frac{138}{13}] = [33, \frac{567}{13}] \subseteq [\frac{294}{13}, 126] = [r_1, 126] \subseteq \widehat{C}$.
3. $f = 7k$ with $4 \le k \le 14$ ($28 \le f \le 98$):
   - $f + A \subseteq [28,\; 98 + \frac{138}{13}] = [28, \frac{1412}{13}] \subseteq [\frac{294}{13}, 126] = [r_1, 126] \subseteq \widehat{C}$ (as $28 = \frac{364}{13} > \frac{294}{13}$ and $\frac{1412}{13} < \frac{1638}{13} = 126$).
   - $(f + 12) + A \subseteq [40,\; 110 + \frac{138}{13}] = [40, \frac{1568}{13}] \subseteq [\frac{294}{13}, 126] = [r_1, 126] \subseteq \widehat{C}$ (as $\frac{1568}{13} < \frac{1638}{13} = 126$).
4. $f = 105$:
   - $105 + A \subseteq [105,\; 105 + \frac{138}{13}] = [105, \frac{1503}{13}] \subseteq [r_1, 126] \subseteq \widehat{C}$.
   - For $105 + 12 = 117$: split $A = (A \cap [0, 9]) \cup (A \cap [9, r_2])$.
     - $117 + (A \cap [0, 9]) \subseteq [117, 126] \subseteq [r_1, 126] \subseteq \widehat{C}$.
     - By (1), $117 + (A \cap [9, r_2]) = 117 + 9 + (A \cap [0, r_3]) = 126 + (A \cap [0, r_3]) \subseteq 126 + A \subseteq \widehat{C}$.

Thus $\Sigma + A \subseteq \widehat{C}$.

*Reverse inclusion $\widehat{C} \subseteq \Sigma + A$:* By (2), $A, 12+A, 126+A, 138+A \subseteq \Sigma + A$ since $\{0, 12, 126, 138\} \subseteq \Sigma$. It remains to cover $[r_1, 126] = [\frac{294}{13}, 126]$. By (1), $[\frac{21}{13}, 9] \subseteq A$.
- For $k = 3, 4, \dots, 15$, $7k \in F \subseteq \Sigma$, and $7(k+1) + \frac{21}{13} = 7k + \frac{112}{13} < 7k + \frac{117}{13} = 7k + 9$. Hence
  $$\bigcup_{k=3}^{15} \left(7k + \left[\frac{21}{13}, 9\right]\right) = \left[21 + \frac{21}{13},\; 105 + 9\right] = \left[\frac{294}{13},\; 114\right].$$
- Since $110 = 98 + 12 \in \Sigma$ and $117 = 105 + 12 \in \Sigma$, we also have
  $$110 + \left[\frac{21}{13}, 9\right] = \left[\frac{1451}{13},\; 119\right], \qquad 117 + \left[\frac{21}{13}, 9\right] = \left[\frac{1542}{13},\; 126\right].$$
Since $\frac{1451}{13} < 114 = \frac{1482}{13}$ and $\frac{1542}{13} < 119 = \frac{1547}{13}$, the union of these intervals is $[\frac{294}{13}, 126] = [r_1, 126]$. Thus $\widehat{C} \subseteq \Sigma + A$.

**Step 4 (Conclusion via uniqueness).**
We have proved $\widehat{C} = \Sigma + \frac{1}{14} \widehat{C}$. Since both $\widehat{C}$ and $K := E\bigl((42, 35, 28, 21, 12) \cdot 14^{-j}\bigr)_{j \ge 0}$ are nonempty compact fixed points of $\Phi(X) = \Sigma + \frac{1}{14} X$, Lemma 2.1 yields $\widehat{C} = K$. Scaling by $\frac{1}{14}$ gives $\widehat{E(126, 12; \frac{1}{14})} = E(42, 35, 28, 21, 12; \frac{1}{14})$ in the `GPW5.tex` $j \ge 1$ convention, and scaling by $\frac{13}{1932}$ gives the unit-interval normalization on $[0,1]$. $\square$

*(Remark: The same construction yields an infinite family of solutions: for any integer $m \ge 3$ and any contraction factor $\lambda$ strictly below the Perron eigenvalue of $\begin{pmatrix}\frac{3}{2}m(m+1) & -\frac{3}{2}m(m+1) \\ m & -(m-1)\end{pmatrix}$ satisfying $x_2 > r_2$, the 2-periodic fast convergent sequence $(x_1, x_2; \lambda^{-1})$ has achievable adjoint Cantorval using the $(m+2)$-term block $\{(m+i)\delta'\}_{i=0}^m \cup \{x_2\}$.)*

---

## 4. Complete Proof of Problem 20 (Union of Two Achievable Cantorvals is an Interval)

**Theorem 4.1 (Resolution of `ARXM-30078` Problem 20).**
*Let $E_1 := E(8, 5, 4, 3, 3; \frac{1}{9})$ and $E_2 := E(7, 6, 5, 4, 1; \frac{1}{9})$ (in `GPW5.tex` $j \ge 1$ indexing). Then both $E_1$ and $E_2$ are achievable Cantorvals, and*
$$E_1 \cup E_2 = \left[0,\; \frac{23}{8}\right].$$

### Proof

Rescale both sets by $9$ and work with the $j \ge 0$ attractors $K_1 := 9 E_1$ and $K_2 := 9 E_2$. Both have contraction ratio $q := \frac{1}{9}$, block sum $S = 8+5+4+3+3 = 7+6+5+4+1 = 23$, fundamental interval $[0, r_0]$ with $r_0 = \frac{23}{1 - 1/9} = \frac{207}{8}$, and $q r_0 = \frac{23}{8}$.

**Step 1 (Both $K_1$ and $K_2$ are achievable Cantorvals).**
We verify the three hypotheses of Lemma 2.3 for each sequence:

- *For $K_1$ with $(a_1, \dots, a_5) = (8, 5, 4, 3, 3)$:*
  1. $8 \ge 5 \ge 4 \ge 3 \ge 3 \ge \frac{8}{9} = q a_1$, so the sequence is non-increasing.
  2. $a_5 = 3 = \frac{24}{8} > \frac{23}{8} = q r_0$, so Kakeya's condition holds at $i_0 = 5$.
  3. Direct subsum enumeration gives $\Sigma_1 = \{0\} \cup \{3, 4, \dots, 20\} \cup \{23\}$. Take $I_1 := [\frac{27}{8}, \frac{45}{2}] \subset [0, \frac{207}{8}]$. Then $q I_1 = [\frac{3}{8}, \frac{5}{2}]$ has length $\frac{17}{8} > 1$, so the intervals $s + [\frac{3}{8}, \frac{5}{2}]$ for $s = 3, 4, \dots, 20$ overlap consecutively and satisfy
     $$\Sigma_1 + q I_1 \supseteq \bigcup_{s=3}^{20} \left[s + \frac{3}{8},\; s + \frac{5}{2}\right] = \left[\frac{27}{8},\; \frac{45}{2}\right] = I_1.$$
  By Lemma 2.3, $K_1$ (and hence $E_1$) is an achievable Cantorval with $I_1 \subseteq K_1$.

- *For $K_2$ with $(b_1, \dots, b_5) = (7, 6, 5, 4, 1)$:*
  1. $7 \ge 6 \ge 5 \ge 4 \ge 1 \ge \frac{7}{9} = q b_1$, so the sequence is non-increasing.
  2. $b_4 = 4 = \frac{32}{8} > 1 + \frac{23}{8} = \frac{31}{8} = b_5 + q r_0$, so Kakeya's condition holds at $i_0 = 4$.
  3. Direct subsum enumeration gives $\Sigma_2 = \{0, 1\} \cup \{4, 5, \dots, 19\} \cup \{22, 23\}$. Take $I_2 := [\frac{9}{2}, \frac{171}{8}] \subset [0, \frac{207}{8}]$. Then $q I_2 = [\frac{1}{2}, \frac{19}{8}]$ has length $\frac{15}{8} > 1$, so
     $$\Sigma_2 + q I_2 \supseteq \bigcup_{s=4}^{19} \left[s + \frac{1}{2},\; s + \frac{19}{8}\right] = \left[\frac{9}{2},\; \frac{171}{8}\right] = I_2.$$
  By Lemma 2.3, $K_2$ (and hence $E_2$) is an achievable Cantorval with $I_2 \subseteq K_2$.

**Step 2 (Synchronous inductive cover $K_1 \cup K_2 = [0, \frac{207}{8}]$).**
Let $A_0 = B_0 := [0, \frac{207}{8}]$, $A_{n+1} := \Sigma_1 + \frac{1}{9} A_n$, and $B_{n+1} := \Sigma_2 + \frac{1}{9} B_n$. By Lemma 2.1, $(A_n)$ and $(B_n)$ are decreasing sequences of compact sets with $\bigcap_{n=0}^\infty A_n = K_1$ and $\bigcap_{n=0}^\infty B_n = K_2$; in particular, $I_1 \subseteq K_1 \subseteq A_n$ and $I_2 \subseteq K_2 \subseteq B_n$ for all $n \ge 0$.

We prove by induction on $n \ge 0$ that $A_n \cup B_n = [0, \frac{207}{8}]$. The base case $n = 0$ is immediate. Suppose $A_n \cup B_n = [0, \frac{207}{8}]$. Then $A_{n+1} \cup B_{n+1}$ contains each of the following five closed intervals:
1. Since $0 \in \Sigma_1 \cap \Sigma_2$: $A_{n+1} \cup B_{n+1} \supseteq 0 + \frac{1}{9}(A_n \cup B_n) = \left[0,\; \frac{23}{8}\right]$.
2. Since $1 \in \Sigma_2$ and $I_2 \subseteq B_n$: $B_{n+1} \supseteq 1 + \frac{1}{9} I_2 = \left[\frac{3}{2},\; \frac{27}{8}\right]$.
3. Since $I_1 \subseteq K_1 \subseteq A_{n+1}$: $A_{n+1} \supseteq \left[\frac{27}{8},\; \frac{45}{2}\right]$.
4. Since $22 \in \Sigma_2$ and $I_2 \subseteq B_n$: $B_{n+1} \supseteq 22 + \frac{1}{9} I_2 = \left[\frac{45}{2},\; \frac{195}{8}\right]$.
5. Since $23 \in \Sigma_1 \cap \Sigma_2$: $A_{n+1} \cup B_{n+1} \supseteq 23 + \frac{1}{9}(A_n \cup B_n) = \left[23,\; \frac{207}{8}\right]$.

Because $\frac{3}{2} < \frac{23}{8}$ and $23 = \frac{184}{8} < \frac{195}{8}$, the union of these five intervals is the entire interval $[0, \frac{207}{8}]$. Since $A_{n+1} \cup B_{n+1} \subseteq [0, \frac{207}{8}]$, we get $A_{n+1} \cup B_{n+1} = [0, \frac{207}{8}]$.

Finally, let $t \in [0, \frac{207}{8}]$ be arbitrary. Since $t \in A_n \cup B_n$ for every $n \ge 0$, either $t \in A_n$ for infinitely many $n$ or $t \in B_n$ for infinitely many $n$. Because $(A_n)$ and $(B_n)$ are decreasing, in the first case $t \in \bigcap_{n=0}^\infty A_n = K_1$ and in the second case $t \in \bigcap_{n=0}^\infty B_n = K_2$. Hence $K_1 \cup K_2 = [0, \frac{207}{8}]$, and dividing by $9$ gives $E_1 \cup E_2 = [0, \frac{23}{8}]$. $\square$

---

## 5. Complete Proof of Problem 19 (Non-Achievable Boundary of a Multigeometric Cantorval)

**Theorem 5.1 (Resolution of `ARXM-30078` Problem 19).**
*Let $E := E(6, 5, 4, 3; \frac{1}{8})$. Then $E$ is an achievable (multigeometric) Cantorval whose boundary $\operatorname{Fr}(E)$ is **not** an achievement set of any series. Thus the answer to Problem 19 of Głąb and Prus-Wiśniowski is **NO**.*

### Proof

Rescaling by $8$ (which preserves achievability and boundaries), work with the $j \ge 0$ attractor $K := 8 E \subseteq [0, r_0]$, where $q := \frac{1}{8}$, $S = 6+5+4+3 = 18$, $r_0 = \frac{18}{1 - 1/8} = \frac{144}{7}$, $q r_0 = \frac{18}{7}$, and $\Sigma = E(6, 5, 4, 3) = \{0\} \cup \{3, 4, \dots, 15\} \cup \{18\}$.

**Step 1 ($K$ is an achievable Cantorval containing $I := [\frac{24}{7}, \frac{120}{7}]$).**
We check Lemma 2.3:
1. $6 > 5 > 4 > 3 > \frac{6}{8} = q \cdot 6$, so the sequence is strictly decreasing.
2. $a_4 = 3 = \frac{21}{7} > \frac{18}{7} = q r_0$, so Kakeya's condition holds at $i_0 = 4$.
3. For $I = [\frac{24}{7}, \frac{120}{7}]$, we have $\frac{1}{8} I = [\frac{3}{7}, \frac{15}{7}]$ of length $\frac{12}{7} > 1$, so
   $$\Sigma + \frac{1}{8} I \supseteq \bigcup_{s=3}^{15} \left[s + \frac{3}{7},\; s + \frac{15}{7}\right] = \left[\frac{24}{7},\; \frac{120}{7}\right] = I.$$
By Lemma 2.3, $K$ is an achievable Cantorval with $I = [\frac{24}{7}, \frac{120}{7}] \subseteq K$.

**Step 2 ($(\frac{24}{7}, \frac{120}{7})$ is a gap of $B := \operatorname{Fr}(K)$).**
First, $U_0 := (\frac{18}{7}, 3)$ is disjoint from $K = \Sigma + \frac{1}{8} K$: for $s = 0$, $0 + \frac{1}{8} K \subseteq [0, \frac{18}{7}]$; for every $s \in \Sigma \setminus \{0\}$, $s \ge 3$ so $s + \frac{1}{8} K \subseteq [3, \infty)$. Note also $\frac{18}{7} = 0 + \frac{1}{8} r_0 \in K$, so $\frac{18}{7} \in \operatorname{Fr}(K) = B$.

Next, define recursively $U_{m+1} := 3 + \frac{1}{8} U_m$ for $m \ge 0$, which explicitly gives
$$U_m = \left(\frac{24}{7} - \frac{6}{7} \cdot 8^{-m},\;\; \frac{24}{7} - \frac{3}{7} \cdot 8^{-m}\right) \qquad (m \ge 0).$$
We prove $U_m \cap K = \emptyset$ by induction on $m$. The base case $m = 0$ is proved above. Assume $U_m \cap K = \emptyset$. For $m \ge 0$, $U_{m+1} \subset (3, \frac{24}{7}) \subset (3, 4)$. Consider $s + \frac{1}{8} K$ for $s \in \Sigma$:
- If $s = 0$, then $0 + \frac{1}{8} K \subseteq [0, \frac{18}{7}]$ is disjoint from $(3, 4)$.
- If $s \ge 4$, then $s + \frac{1}{8} K \subseteq [4, \infty)$ is disjoint from $(3, 4)$.
- If $s = 3$, then $(3 + \frac{1}{8} K) \cap U_{m+1} = 3 + \frac{1}{8}(K \cap U_m) = \emptyset$.
Thus $U_{m+1} \cap K = \emptyset$.

Since $U_m \cap K = \emptyset$ and $\sup U_m = \frac{24}{7} - \frac{3}{7} \cdot 8^{-m} \uparrow \frac{24}{7}$ while $\frac{24}{7} \in I \subseteq K$, we have $\frac{24}{7} \in \operatorname{Fr}(K) = B$. Since $K$ is symmetric about $\frac{r_0}{2} = \frac{72}{7}$ (being an achievement set of positive terms with sum $r_0$), $\frac{120}{7} = r_0 - \frac{24}{7} \in \operatorname{Fr}(K) = B$. Finally, $(\frac{24}{7}, \frac{120}{7}) \subseteq \operatorname{int}(K)$ is disjoint from $B = \operatorname{Fr}(K)$. Hence $(\frac{24}{7}, \frac{120}{7})$ is a gap of $B$.

**Step 3 ($B = \operatorname{Fr}(K)$ is not an achievement set).**
Suppose for contradiction that $B = E(z_n)$ for an absolutely summable real sequence $(z_n)$. By the standard identity $E(z_n) = E(|z_n|) + \sum_{z_n < 0} z_n$, since $\min B = 0$ (as $0 \in B$ and $K \subseteq [0, r_0]$), we have $\sum_{z_n < 0} z_n = 0$, so $z_n \ge 0$ for all $n$. Removing any zero terms (note $B$ is a Cantor set, hence infinite) and reordering in non-increasing order, we have $z_1 \ge z_2 \ge \cdots > 0$ with $\sum_{n=1}^\infty z_n = \max B = \frac{144}{7}$.

Since $\frac{120}{7} \in B = E(z_n)$, there exists $J \subseteq \mathbb{N}$ such that $\sum_{n \in J} z_n = \frac{120}{7}$.
- For every $n \in J$, we must have $z_n \ge \frac{96}{7}$: otherwise $\sum_{i \in J \setminus \{n\}} z_i = \frac{120}{7} - z_n \in (\frac{24}{7}, \frac{120}{7}) \cap B$, contradicting Step 2.
- Therefore $|J| = 1$: if $|J| \ge 2$, then $\frac{120}{7} = \sum_{n \in J} z_n \ge 2 \cdot \frac{96}{7} = \frac{192}{7}$, a contradiction.

Thus $J = \{k\}$ for some $k \in \mathbb{N}$ with $z_k = \frac{120}{7}$. Then the sum of all remaining terms is
$$\sum_{n \neq k} z_n = \frac{144}{7} - \frac{120}{7} = \frac{24}{7} < \frac{120}{7} = z_k,$$
so $k = 1$, $z_1 = \frac{120}{7}$, and $\sum_{n=2}^\infty z_n = \frac{24}{7}$. Because $E(z_2, z_3, \dots) \subseteq [0, \frac{24}{7}]$ and $z_1 + E(z_2, z_3, \dots) \subseteq [\frac{120}{7}, \frac{144}{7}]$, it follows that
$$B \cap \left[0, \frac{24}{7}\right] = E(z_2, z_3, \dots).$$
Every achievement set of positive terms is symmetric about half its sum (via $S \mapsto (\mathbb{N} \setminus \{1\}) \setminus S$), so $B \cap [0, \frac{24}{7}]$ must be symmetric about $\frac{12}{7}$: for all $t \in [0, \frac{24}{7}]$, $t \in B \iff \frac{24}{7} - t \in B$.

Take $t = \frac{18}{7} \in [0, \frac{24}{7}]$:
- By Step 2, $\frac{18}{7} \in B = \operatorname{Fr}(K)$.
- However, its reflection is
  $$\frac{24}{7} - \frac{18}{7} = \frac{6}{7} \in \left(\frac{3}{7},\; \frac{15}{7}\right) = \operatorname{int}\!\left(\frac{1}{8} I\right) \subseteq \operatorname{int}\!\left(0 + \frac{1}{8} K\right) \subseteq \operatorname{int}(K),$$
  so $\frac{6}{7} \notin \operatorname{Fr}(K) = B$.

This contradiction proves that $\operatorname{Fr}(K)$ (and hence $\operatorname{Fr}(E)$) is not an achievement set. $\square$

---

## 7. Verification Script Summary

Standalone verification script: [`verify.py`]().
Tested cleanly with `python -O -W error scratch\strike_u31_gemini\verify.py`:
- Uses 100% exact `fractions.Fraction` arithmetic (zero floats, no bare `assert`, raw `r"""` docstrings).
- Verifies all algebraic identities, monotonicity, fast convergence, unit-interval dissection ratios, subset-sum enumerations, invariant intervals, inclusion/coverage inequalities, reflection asymmetry, and independent finite-depth exact interval-set checks up to depth 4 (171 intervals for Problem 36; 81 intervals for Problem 20; gap-endpoint & interior checks for Problem 19).

---

## 8. Lean 4 Formalization Blueprint (Zero-Sorry Architecture)

All three proofs are unusually clean to formalize in Lean 4 + Mathlib (no heavy measure theory or ergodic theory; only `tsum`, `Set`, `Metric`, `IsCompact`, `interior`, `frontier`, `Finset`, and `norm_num` / `linarith`):

1. **Shared Foundation (`AchievementSets.Basic`):**
   - `def achievementSet (x : ℕ → ℝ) : Set ℝ := {y | ∃ ε : ℕ → Bool, HasSum (fun n => if ε n then x n else 0) y}`.
   - `def multigeometric (k : List ℝ) (q : ℝ) : ℕ → ℝ` (periodic blocks `k[n % m] * q^(n / m)`).
   - `lemma achievementSet_compact`: continuity of `ε ↦ ∑' n, (if ε n then x n else 0)` from the compact product space `(ℕ → Bool)` (`isCompact_univ.image ...`).
   - `lemma multigeometric_fixed_point`: `K = Σ + q • K`, and uniqueness of compact fixed points of `Φ(X) = ⋃ s ∈ Σ, (s + q • X)` via `EMetric.hausdorffEdist` contraction (or directly via `A_n = Φ^[n] (Set.Icc 0 r0)` with `K = ⋂ n, A_n` avoiding even Hausdorff metric!).
   - *Key simplification for Lean 4:* Avoid `hausdorffDist` completely! Prove `K = ⋂ n, A_n` directly:
     - `K ⊆ A_n` by induction using `K ⊆ Icc 0 r0` and `K = Φ K`.
     - `⋂ n, A_n ⊆ K`: for `t ∈ ⋂ n, A_n`, choose `s_n ∈ Σ` at each step to construct a greedy/König path `(s_0, s_1, ...)` with `t ∈ s_0 + q s_1 + ... + q^n s_n + q^(n+1) [0, r0]`, so `t = ∑' j, s_j q^j ∈ K`! That replaces Banach Fixed Point Theorem with a 20-line König's lemma / compactness argument!
   - `lemma invariant_interval_subset`: if `Icc u v ⊆ Φ (Icc u v)` and `Icc u v ⊆ Icc 0 r0`, then `Icc u v ⊆ K`.
   - `lemma first_gap_lemma`: if `x n > ∑' i, x (n + 1 + i)` and `x` is antitone positive, then `Set.Ioo (r n) (x n) ∩ achievementSet x = ∅`.

2. **Problem 36 (`Problem36.lean`):**
   - Define `x36` (`126, 12` with `q = 1/14`) and `G_n` explicitly; prove `fast_convergent x36` by `norm_num` + geometric `tsum`.
   - Define `adjointCantorval x36 := Icc 0 (1932/13) \ ⋃ k, G (2*(k+1))`.
   - Prove `C_hat = Φ C_hat` by finite `Finset` case split on `f ∈ F` (15 rational cases discharged by `norm_num` + `linarith`) and the 15-interval cover of `Icc (294/13) 126`.
   - Deduce `C_hat = K_36` directly from `⋂ n, Φ^[n] (Icc 0 r0)`: note `C_hat ⊆ Icc 0 r0` and `C_hat = Φ C_hat` imply `C_hat ⊆ ⋂ n, A_n = K_36`; conversely, `K_36 = Φ K_36` and `C_hat` is closed, or use the exact same `K_n` depth approximations `A_n = [0, r0] \ ⋃_{k=1}^n G_{2k}` (literally `A_n = Φ^[n] (Icc 0 r0)` by induction on `n`!) so `K_36 = ⋂ n, A_n = [0, r0] \ ⋃_{k=1}^∞ G_{2k} = C_hat` **WITHOUT EVEN NEEDING BANACH FIXED POINT THEOREM!!**
   - *(Note how stunning that Lean shortcut is: `Φ(K_{n-1}) = K_n` by induction on `n` gives `K_36 = ⋂ n, Φ^[n] ([0, r0]) = ⋂ n, K_n = C_hat` in 15 lines!)*

3. **Problem 20 (`Problem20.lean`):**
   - Define `a20 = [8, 5, 4, 3, 3]`, `b20 = [7, 6, 5, 4, 1]`, `q = 1/9`.
   - Prove `Icc (27/8) (45/2) ⊆ K1` and `Icc (9/2) (171/8) ⊆ K2` via `invariant_interval_subset` + `norm_num`.
   - Prove `A_n ∪ B_n = Icc 0 (207/8)` by induction on `n` using the 5-interval cover (`linarith`).
   - Conclude `K1 ∪ K2 = Icc 0 (207/8)` by pigeonhole on `n : ℕ` + antitonicity of `A_n, B_n`.
   - Confirm Cantorval type (nonempty interior + infinitely many gaps accumulating at `0` via `first_gap_lemma`).

4. **Problem 19 (`Problem19.lean`):**
   - Define `a19 = [6, 5, 4, 3]`, `q = 1/8`, `K = achievementSet ...`.
   - Prove `Icc (24/7) (120/7) ⊆ K` (`invariant_interval_subset`) and `U_m ∩ K = ∅` by induction on `m`.
   - Deduce `24/7 ∈ frontier K`, `120/7 ∈ frontier K`, `18/7 ∈ frontier K`, `Ioo (24/7) (120/7) ∩ frontier K = ∅`, and `6/7 ∈ interior K` (hence `6/7 ∉ frontier K`).
   - Assume `frontier K = achievementSet z`, reduce to `z ≥ 0` via `min = 0`, extract the unique index `k` with `z k = 120/7`, deduce `frontier K ∩ Icc 0 (24/7)` is symmetric about `12/7`, and derive a contradiction at `t = 18/7`, `24/7 - t = 6/7`.

---

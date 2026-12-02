# [ARXM-30128] Solution: Unconditional Disproof of Candidate (c7) and Universal Replacement Bound sp V_t(K) <= 4 td(K) - 2

**Target Problem:** `ARXM-30128` — Michał Jabłonowski, *Integer Knot Invariants: Inequalities, Computations, and Open Problems*, `arXiv:2605.22652v5` (May 2026), **Section 5 (Candidate inequalities and partial results), Candidate `(c7)`**:
$$\left\lceil \frac{\mathrm{sp}V_t(K)}{2} \right\rceil \le \mathrm{td}(K).$$

**Verdict:** **DISPROVED UNCONDITIONALLY**, together with:
1. A minimal explicit **13-crossing prime non-alternating counterexample** $K = P(-3, -3, -3, 1, 3)$ having **exact** $\mathrm{sp}V_t(K) = 11$ and **exact** $\mathrm{td}(K) = 5$, yielding $\lceil 11/2 \rceil = 6 > 5 = \mathrm{td}(K)$.
2. An explicit **4-parameter infinite family of prime counterexamples** $K(a_1, a_2, a_3, b) = P(-(2a_1+1), -(2a_2+1), -(2a_3+1), 1, 2b+1)$ ($a_1, a_2, a_3, b \ge 1$) with closed-form $\mathrm{sp}V_t = 2(a_1 + a_2 + a_3 + b) + 3$ and $\mathrm{td} \le a_1 + a_2 + a_3 + b + 1$.
3. An explicit **unbounded linear-gap family** $K^{\# m}$ ($m \ge 1$) satisfying $\lceil \mathrm{sp}V_t(K^{\# m})/2 \rceil - \mathrm{td}(K^{\# m}) \ge \lceil m/2 \rceil \to +\infty$ and $\mathrm{sp}V_t(K^{\# m}) / \mathrm{td}(K^{\# m}) \ge 11/5 = 2.2$.
4. A **sharp universal replacement theorem**: `(c7)` holds unconditionally whenever $\mathrm{td}(K) \le 2$ (max $\mathrm{sp}V_t = 4$, tight at $4_1$), while for every non-trivial knot $K$,
   $$\mathrm{sp}V_t(K) \le 4\,\mathrm{td}(K) - 2 \qquad \Longleftrightarrow \qquad \left\lceil \frac{\mathrm{sp}V_t(K) + 2}{4} \right\rceil \le \mathrm{td}(K),$$
   establishing the unconditional asymptotic constant bracket $11/5 \le \sup_{K \ne U_1} \mathrm{sp}V_t(K)/\mathrm{td}(K) \le 4$ (with the one-sided degree bound $\max\deg_t V_K \le 2\,\mathrm{td}(K)$ sharp for all even depths via $T(2,3)^{\# m}$).

---

## 1. Exact Verbatim Primary-Source Statement

**Primary source downloaded to:** `<primary-source-archive>` (`arXiv:2605.22652v5`, extracted from `https://arxiv.org/e-print/2605.22652v5`).

### 1.1 Verbatim Problem Statement (Section 5, *Candidate inequalities and partial results*, lines 1951–1968)

> All nine candidates below pass the recorded-interval and graph-theoretic screen: each has an exact-equality witness and a strict witness, none is contradicted by the recorded intervals, and none follows by transitivity from the $47$ established arrows even after adjoining the other eight candidates. These tests do not establish universal validity. None of the candidates (c1)--(c9) is imposed in the database propagation.
> $$\text{(c7)}\qquad \lceil \mathrm{sp}V_t / 2 \rceil \le \mathrm{td}.$$

In the accompanying witness table (Section 5, line 1985), across the $12{,}965$ prime knots through $13$ crossings in `NewDB5`, Candidate `(c7)` recorded $38$ exact-equality witnesses, $9{,}023$ strict witnesses, $11{,}206$ certified rows, and $0$ contradicted rows (leaving $1{,}759$ unresolved rows). In Proposition 5.9 (`prop:filters`, item (iv), lines 2502 and 2525–2528), the author notes:
> (iv) A counterexample to (c7) satisfies $\mathrm{sp}V_t(K) \ge 4g(K) + 1$.

And in Remark 5.10 (`rem:reduce`, lines 2546–2547):
> For (c7), it must be a non-torus knot with $\mathrm{sp}V_t \ge 4g + 1$.

### 1.2 Verbatim Conventions and Definitions

- **Convention 1.2 (`conv:poly`):**
  > For the HOMFLY--PT polynomial we use the normalisation $P_U(a, z) = 1$ and
  > $$a\,P_{L_+}(a, z) - a^{-1} P_{L_-}(a, z) = z\,P_{L_0}(a, z).$$
  > Thus, $P_K(1, z)$ is the Conway polynomial $\nabla_K(z)$ and, up to multiplication by a unit $\pm t^r$, $\Delta_K(t) = \nabla_K(t^{1/2} - t^{-1/2})$.

  Under the standard Jones specialization $a = t^{-1}$ and $z = t^{1/2} - t^{-1/2}$, this becomes
  $$t^{-1} V_{L_+}(t) - t\,V_{L_-}(t) = (t^{1/2} - t^{-1/2}) V_{L_0}(t), \qquad V_{U_1}(t) = 1,$$
  with the $r$-component unlink $U_r$ ($r \ge 1$) having $P_{U_r}(a, z) = ((a - a^{-1})/z)^{r-1}$ and $V_{U_r}(t) = (-t^{1/2} - t^{-1/2})^{r-1}$.

- **Appendix A, Item 4 (`td(K)`):**
  > **Skein tree depth $\mathrm{td}(K)$.** An ordinary oriented binary skein tree has a diagram of $K$ at its root and unlink diagrams at its leaves. At each internal vertex, a crossing is chosen; one child is obtained by switching that crossing and the other by applying its oriented smoothing. These are the two terms obtained by solving the HOMFLY--PT skein relation of Convention `conv:poly` for the parent. Reidemeister moves and diagram isotopies may be made without cost between resolutions. The depth is the maximum number of edges in a root-to-leaf path, counting *both* switching and smoothing edges. The skein tree depth $\mathrm{td}(K)$ is the minimum of this depth over all such trees and all diagrams of $K$; the same definition applies to links.

- **Appendix A, Item 30 (`spV(K)`):**
  > **Span of the Jones polynomial $\mathrm{sp}V_t(K)$.** The span of the Jones polynomial is defined by $\mathrm{sp}V_t(K) = \deg_{\max} V_K(t) - \deg_{\min} V_K(t)$, where $V_K(t)$ denotes the Jones polynomial of the knot.

- **Section 3, Theorem 3.1 (`prop:td-leading`) and Corollary 3.3 (`cor:td-conway`):**
  > If $L$ admits an ordinary oriented binary skein tree of depth $d = \deg_z P_L \ge 0$, then $p_d(a) := [z^d] P_L(a, z) \in \mathcal{M}_d := \{(-1)^q a^{2q-d} : q = 0, \dots, d\}$. Consequently, $p_d(a) \notin \mathcal{M}_d \implies \mathrm{td}(L) \ge d + 1$.
  > In particular, for a knot $K$ with $d = \deg_z P_K$ and $\nabla_K(z) = \sum_j c_j z^j$, if $c_d \notin \{1, -1\}$ then $\mathrm{td}(K) \ge d + 1$.

---

## 3. Preliminaries on All-Odd Pretzel Diagrams and Antiparallel Skein Moves

Let $k \ge 1$ and let $(p_1, \dots, p_k)$ be a tuple of non-zero odd integers. The standard planar pretzel diagram $P(p_1, \dots, p_k)$ consists of $k$ vertical twist columns arranged cyclically from left to right (indices modulo $k$), where column $i$ contains $m_i = |p_i|$ vertical crossings stacked top-to-bottom ($j = 0, \dots, m_i - 1$):
- If $p_i > 0$, every crossing in column $i$ has the NW–SE strand passing **over** the NE–SW strand.
- If $p_i < 0$, every crossing in column $i$ has the NE–SW strand passing **over** the NW–SE strand.
- Top arc $T_i$ connects the top-right endpoint of column $i$ to the top-left endpoint of column $i+1 \pmod k$; bottom arc $B_i$ connects the bottom-right endpoint of column $i$ to the bottom-left endpoint of column $i+1 \pmod k$.

### Lemma 3.1 (Global Antiparallel Orientation, Writhe, and Component Count)
Let $p_1, \dots, p_k$ be non-zero odd integers. Assign the **canonical antiparallel orientation** to $P(p_1, \dots, p_k)$ in which every top arc $T_i$ goes left-to-right (from top-right of column $i$ to top-left of column $i+1 \pmod k$, so the left strand enters every column going **down** and the right strand exits going **up**) and every bottom arc $B_i$ goes left-to-right (from bottom-right of column $i$ to bottom-left of column $i+1 \pmod k$). Then:
1. This orientation is globally consistent across all edges of $P(p_1, \dots, p_k)$.
2. At every crossing $(i, j)$ in column $i$, the oriented crossing sign equals $\mathrm{sgn}(p_i)$. Hence the writhe of the diagram is $w = \sum_{i=1}^k p_i$.
3. The link $P(p_1, \dots, p_k)$ has $1$ component (a knot) if $k$ is odd, and $2$ components if $k$ is even.

**Proof.**
Since $m_i = |p_i|$ is odd, a strand entering the top-left of column $i$ (going down) alternates sides $m_i$ times and exits at the bottom-right (going down); a strand entering the bottom-left (going up) exits at the top-right (going up). Thus at even row index $j$ ($0, 2, \dots, m_i - 1$), the two strands run NW$\to$SE (vector $(1, -1)$) and SW$\to$NE (vector $(1, 1)$); at odd row index $j$ ($1, 3, \dots, m_i - 2$), they run NE$\to$SW (vector $(-1, -1)$) and SE$\to$NW (vector $(-1, 1)$). Every external arc $T_i$ connects an outgoing top-right to an incoming top-left, and every $B_i$ connects an outgoing bottom-right to an incoming bottom-left, proving (1).

For (2), compute $\det(v_{\mathrm{over}}, v_{\mathrm{under}}) = x_{\mathrm{over}} y_{\mathrm{under}} - y_{\mathrm{over}} x_{\mathrm{under}}$:
- At even $j$ with $p_i > 0$ (NW–SE over): $\det((1,-1),(1,1)) = +2 > 0$, sign $+1$.
- At even $j$ with $p_i < 0$ (NE–SW over): $\det((1,1),(1,-1)) = -2 < 0$, sign $-1$.
- At odd $j$ with $p_i > 0$ (NW–SE over): $\det((-1,1),(-1,-1)) = +2 > 0$, sign $+1$.
- At odd $j$ with $p_i < 0$ (NE–SW over): $\det((-1,-1),(-1,1)) = -2 < 0$, sign $-1$.

Thus every crossing in column $i$ has oriented sign $\mathrm{sgn}(p_i)$, and $w = \sum_{i=1}^k |p_i|\mathrm{sgn}(p_i) = \sum_{i=1}^k p_i$.

For (3), tracing a strand forward from top-left of column $i$ gives:
- Top-left of col $i$ (down) $\to$ bottom-right of col $i$ (down) $\xrightarrow{B_i\text{ (L}\to\text{R)}}$ bottom-left of col $i+1$ (up) $\to$ top-right of col $i+1$ (up) $\xrightarrow{T_{i+1}\text{ (L}\to\text{R)}}$ top-left of col $i+2 \pmod k$ (down).

Thus one full pass advances the column index by $+2 \pmod k$. Since $\gcd(2, k) = 1$ for $k$ odd and $\gcd(2, k) = 2$ for $k$ even, the diagram has $1$ component for $k$ odd and $2$ components for $k$ even. $\square$

### Lemma 3.2 (Local Diagrammatic Moves on Antiparallel Odd Pretzels)
With the canonical antiparallel orientation of Lemma 3.1, the following oriented diagram isotopies and skein resolutions hold:
1. **Crossing switch in column $i$:** Switching one crossing in column $i$ replaces $p_i$ by $p_i - 2\,\mathrm{sgn}(p_i)$ via a single Reidemeister II move (when $|p_i| \ge 3$), or flips $p_i = \pm 1$ to $\mp 1$.
2. **Oriented smoothing in column $i$:** Applying the oriented smoothing to any crossing in column $i$ replaces the entire column $i$ by two horizontal caps (preserving the L$\to$R orientation of top and bottom arcs) via $|p_i| - 1$ Reidemeister I moves. For $k \ge 2$, this deletes column $i$, producing $P(p_1, \dots, \widehat{p_i}, \dots, p_k)$ with its canonical antiparallel orientation; for $k = 1$, it produces the $2$-component unlink $U_2$.
3. **Adjacent $(+1, -1)$ Reidemeister II cancellation:** If two cyclically adjacent columns have parameters $+1$ and $-1$, then a single Reidemeister II move cancels both columns into two horizontal arcs:
   - For $k \ge 3$, $P(\dots, +1, -1, \dots) \cong P(\dots, \dots)$ (removing both columns while preserving the canonical orientation).
   - For $k = 2$, $P(+1, -1) \cong U_2$ (the $2$-component unlink).
4. **Base cases ($k = 1$ and $k = 2$):**
   - For any odd $p$, $P(p)$ is the unknot $U_1$ (by $|p|$ Reidemeister I moves).
   - For any odd $x, y$, $P(x, y)$ is the antiparallel $(2, x+y)$-torus link $T(2, x+y)_{\mathrm{anti}}$ (which has $x+y$ even), and
     $$\mathrm{td}\big(P(x, y)\big) \le \frac{|x + y|}{2}.$$

**Proof.**
(1) In a stack of $|p_i| \ge 3$ crossings of the same sign $\varepsilon = \mathrm{sgn}(p_i)$, switching one crossing creates an adjacent pair of opposite crossings between the same two strands, which cancels by one Reidemeister II move to leave $|p_i| - 2$ crossings of sign $\varepsilon$. For $|p_i| = 1$, switching simply changes $\pm 1$ to $\mp 1$.

(2) Consider any crossing $(i, j)$ in column $i$. By Lemma 3.1:
- If $j$ is even, incoming strands are at NW and SW, outgoing at NE and SE, so the oriented smoothing connects NW$\to$NE (top horizontal cap) and SW$\to$SE (bottom horizontal cap).
- If $j$ is odd, incoming strands are at NE and SE, outgoing at NW and SW, so the oriented smoothing connects NE$\to$NW (top cap) and SE$\to$SW (bottom cap).

In either case, the $j$ crossings above $(i, j)$ now form a chain of $j$ nested vertical twists terminated by a cap, which unwind by $j$ Reidemeister I moves into a single top horizontal arc connecting top-right of column $i-1$ directly to top-left of column $i+1$ (preserving the L$\to$R orientation). Likewise the $m_i - 1 - j$ crossings below $(i, j)$ unwind by $m_i - 1 - j$ Reidemeister I moves into a bottom horizontal arc from bottom-right of column $i-1$ to bottom-left of column $i+1$ (L$\to$R). Thus column $i$ is deleted and the canonical orientation is preserved.

(3) Suppose column $i$ has $p_i = +1$ (NW–SE over NE–SW) and column $i+1$ has $p_{i+1} = -1$ (NE–SW over NW–SE). Trace the two strands passing through the adjacent pair:
- Strand 1 enters top-left of col $i$, passes **over** to bottom-right of col $i$, travels along $B_i$ to bottom-left of col $i+1$, and passes **over** (SW$\to$NE is NE–SW, the over-strand of $p_{i+1} = -1$) to top-right of col $i+1$.
- Strand 2 enters bottom-left of col $i$, passes **under** to top-right of col $i$, travels along $T_i$ to top-left of col $i+1$, and passes **under** to bottom-right of col $i+1$.

Since Strand 1 passes over Strand 2 at both crossings and connects top-left of col $i$ to top-right of col $i+1$ (while Strand 2 connects bottom-left of col $i$ to bottom-right of col $i+1$), a single Reidemeister II move pulls the two strands completely apart into two parallel horizontal arcs, deleting both columns. The case $(-1, +1)$ is identical with over/under swapped. For $k = 2$, the two resulting closed horizontal loops are disjoint unknotted circles, i.e., $U_2$.

(4) For $k = 1$, $T_0$ connects top-right to top-left and $B_0$ connects bottom-right to bottom-left of the single column, so every crossing untwists inductively by a Reidemeister I move, yielding $U_1$. For $k = 2$, $P(x, y)$ consists of two antiparallel twist regions of lengths $x$ and $y$ joined top-to-top and bottom-to-bottom; sliding twists around the top/bottom arcs shows $P(x, y) \cong T(2, x + y)_{\mathrm{anti}}$ (specifically, cancelling opposite crossings via R2 reduces to $m = |x + y|/2$ full twists of sign $\varepsilon = \mathrm{sgn}(x+y)$, i.e. $2m$ crossings). We prove $\mathrm{td}(T(2, 2\varepsilon m)_{\mathrm{anti}}) \le m$ by induction on $m \ge 0$:
- Base $m = 0$: $T(2, 0)_{\mathrm{anti}} = U_2$ has $\mathrm{td} = 0$.
- Step $m \ge 1$: Resolving one crossing of the antiparallel $2m$-twist column:
  - Switching reduces $2m$ crossings to $2m - 2$ crossings (by R2), giving $T(2, 2\varepsilon(m-1))_{\mathrm{anti}}$, which by induction has $\mathrm{td} \le m - 1$.
  - Oriented smoothing caps the twist column and unwinds the remaining $2m - 1$ crossings by Reidemeister I moves into a single unknotted circle $U_1$ ($\mathrm{td} = 0$).
  Hence $\mathrm{td}(T(2, 2\varepsilon m)_{\mathrm{anti}}) \le 1 + \max(m - 1, 0) = m$. $\square$

---

## 4. Main Theorem A: Explicit 13-Crossing Prime Counterexample with Exact $\mathrm{td} = 5$

### Theorem A
Let $K := P(-3, -3, -3, 1, 3)$ be the $5$-strand pretzel knot with standard $13$-crossing diagram. Then:
1. $K$ is a **prime, non-alternating** knot with Seifert genus $g(K) = g_{\mathrm{can}}(K) = 2$ and crossing number $c(K) \in \{12, 13\}$.
2. Its exact Jones polynomial is
   $$V_K(t) = t^{-8} - t^{-7} + t^{-6} - t^{-5} - 3 t^{-4} + 4 t^{-3} - 4 t^{-2} + 7 t^{-1} - 5 + 4 t - 3 t^2 + t^3,$$
   so its exact Jones span is $\mathrm{sp}V_t(K) = 3 - (-8) = 11$.
3. Its exact HOMFLY--PT and Conway polynomials (in Convention `conv:poly`) are
   $$P_K(a, z) = (3a^2 - 2a^4 - a^6 + a^8) + (a^{-2} - 1 - a^6) z^2 + (-1 - a^2) z^4, \qquad \nabla_K(z) = 1 - z^2 - 2 z^4.$$
4. Its exact skein tree depth is **$\mathrm{td}(K) = 5$**.
5. Consequently, Candidate `(c7)` of `ARXM-30128` is **FALSE**:
   $$\left\lceil \frac{\mathrm{sp}V_t(K)}{2} \right\rceil = \left\lceil \frac{11}{2} \right\rceil = 6 > 5 = \mathrm{td}(K).$$

### Proof of Theorem A

#### Step 1: Upper Bound $\mathrm{td}(K) \le 5$ via Explicit 29-Node Skein Tree
Applying Lemma 3.2 at every internal vertex (choosing the leftmost column of value $-3$, or $-1$ once no $-3$ remains, and applying adjacent $(+1, -1)$ R2 cancellation without cost between resolutions) produces the following complete oriented binary skein tree of depth $5$ (29 total nodes: 14 internal nodes, 15 leaves; every leaf is an unlink $U_1$ or $U_2$):

```text
[d=0] ROOT: P(-3, -3, -3, 1, 3)  [resolve col 0, sgn = -1]
  ├── [d=1] SWITCH: P(-1, -3, -3, 1, 3)  [resolve col 1, sgn = -1]
  │     ├── [d=2] SWITCH: P(-1, -1, -3, 1, 3)  [resolve col 2, sgn = -1]
  │     │     ├── [d=3] SWITCH: P(-1, -1, -1, 1, 3) =(R2)=> P(-1, -1, 3)  [resolve col 0, sgn = -1]
  │     │     │     ├── [d=4] SWITCH: P(1, -1, 3) =(R2)=> P(3) = U_1  (LEAF)
  │     │     │     └── [d=4] SMOOTH: P(-1, 3) = T(2, 2)_anti  [resolve col 1, sgn = +1]
  │     │     │           ├── [d=5] SWITCH: P(-1, 1) = U_2  (LEAF)
  │     │     │           └── [d=5] SMOOTH: P(-1) = U_1  (LEAF)
  │     │     └── [d=3] SMOOTH: P(-1, -1, 1, 3) =(R2)=> P(-1, 3)  [resolve col 1, sgn = +1]
  │     │           ├── [d=4] SWITCH: P(-1, 1) = U_2  (LEAF)
  │     │           └── [d=4] SMOOTH: P(-1) = U_1  (LEAF)
  │     └── [d=2] SMOOTH: P(-1, -3, 1, 3)  [resolve col 1, sgn = -1]
  │           ├── [d=3] SWITCH: P(-1, -1, 1, 3) =(R2)=> P(-1, 3)  [resolve col 1, sgn = +1]
  │           │     ├── [d=4] SWITCH: P(-1, 1) = U_2  (LEAF)
  │           │     └── [d=4] SMOOTH: P(-1) = U_1  (LEAF)
  │           └── [d=3] SMOOTH: P(-1, 1, 3) =(R2)=> P(3) = U_1  (LEAF)
  └── [d=1] SMOOTH: P(-3, -3, 1, 3)  [resolve col 0, sgn = -1]
        ├── [d=2] SWITCH: P(-1, -3, 1, 3)  [resolve col 1, sgn = -1]
        │     ├── [d=3] SWITCH: P(-1, -1, 1, 3) =(R2)=> P(-1, 3)  [resolve col 1, sgn = +1]
        │     │     ├── [d=4] SWITCH: P(-1, 1) = U_2  (LEAF)
        │     │     └── [d=4] SMOOTH: P(-1) = U_1  (LEAF)
        │     └── [d=3] SMOOTH: P(-1, 1, 3) =(R2)=> P(3) = U_1  (LEAF)
        └── [d=2] SMOOTH: P(-3, 1, 3)  [resolve col 0, sgn = -1]
              ├── [d=3] SWITCH: P(-1, 1, 3) =(R2)=> P(3) = U_1  (LEAF)
              └── [d=3] SMOOTH: P(1, 3) = T(2, 4)_anti  [resolve col 1, sgn = +1]
                    ├── [d=4] SWITCH: P(1, 1) = T(2, 2)_anti  [resolve col 0, sgn = +1]
                    │     ├── [d=5] SWITCH: P(-1, 1) = U_2  (LEAF)
                    │     └── [d=5] SMOOTH: P(1) = U_1  (LEAF)
                    └── [d=4] SMOOTH: P(1) = U_1  (LEAF)
```

Every leaf is $U_1$ or $U_2$ and every root-to-leaf path has length at most $5$. Thus $\mathrm{td}(K) \le 5$.

#### Step 2: Exact HOMFLY--PT, Conway, and Jones Polynomials (and Lower Bound $\mathrm{td}(K) \ge 5$)
Evaluating the skein relation $a P_{L_+} - a^{-1} P_{L_-} = z P_{L_0}$ bottom-up along the tree above (with $P_{U_1} = 1$ and $P_{U_2} = (a - a^{-1}) z^{-1}$) is purely algebraic and yields:
- $P_{P(-1, 3)} = P_{P(1, 1)} = a^{-2} (a - a^{-1}) z^{-1} + a^{-1} z = (a^{-1} - a^{-3}) z^{-1} + a^{-1} z$.
- $P_{P(1, 3)} = a^{-2} P_{P(1, 1)} + a^{-1} z = (a^{-3} - a^{-5}) z^{-1} + (a^{-1} + a^{-3}) z$.
- $P_{P(-3, 1, 3)} = a^2 (1) - a z P_{P(1, 3)} = (a^2 - a^{-2} + a^{-4}) - (1 + a^{-2}) z^2$.
- $P_{P(-1, -3, 1, 3)} = a^2 P_{P(-1, 3)} - a z (1) = (a - a^{-1}) z^{-1}$.
  *(Check: $a^2((a^{-1}-a^{-3})z^{-1} + a^{-1}z) - az = (a - a^{-1})z^{-1} + az - az = (a - a^{-1})z^{-1}$!)*
- $P_{P(-3, -3, 1, 3)} = a^2 P_{P(-1, -3, 1, 3)} - a z P_{P(-3, 1, 3)} = (a^3 - a) z^{-1} + (-a^3 + a^{-1} - a^{-3}) z + (a + a^{-1}) z^3$.
- $P_{P(-1, -1, 3)} = a^2 (1) - a z P_{P(-1, 3)} = (a^2 - 1 + a^{-2}) - z^2$.
- $P_{P(-1, -1, -3, 1, 3)} = a^2 P_{P(-1, -1, 3)} - a z P_{P(-1, 3)} = (a^4 - a^2 + 1 - 1 + a^{-2}) + (-a^2 - 1) z^2 = (a^4 - a^2 + a^{-2}) - (a^2 + 1) z^2$.
- $P_{P(-1, -3, -3, 1, 3)} = a^2 P_{P(-1, -1, -3, 1, 3)} - a z P_{P(-1, -3, 1, 3)} = (a^6 - a^4 + 1) - (a^4 + a^2) z^2 - (a^2 - 1) = (a^6 - a^4 - a^2 + 2) - (a^4 + a^2) z^2$.
- Finally, at the root:
  $$P_K(a, z) = a^2 P_{P(-1,-3,-3,1,3)} - a z P_{P(-3,-3,1,3)}$$
  $$= \big[(a^8 - a^6 - a^4 + 2a^2) - (a^6 + a^4) z^2\big] - \big[(a^4 - a^2) + (-a^4 + 1 - a^{-2}) z^2 + (a^2 + 1) z^4\big]$$
  $$= (3a^2 - 2a^4 - a^6 + a^8) + (a^{-2} - 1 - a^6) z^2 + (-1 - a^2) z^4.$$

Setting $a = 1$ gives the Conway polynomial
$$\nabla_K(z) = P_K(1, z) = (3 - 2 - 1 + 1) + (1 - 1 - 1) z^2 + (-1 - 1) z^4 = 1 - z^2 - 2 z^4.$$
Since $\deg_z P_K = 4$ and its leading coefficient $p_4(a) = -1 - a^2 \notin \mathcal{M}_4$ (equivalently $c_4 = -2 \notin \{1, -1\}$), Theorem 3.1 (`prop:td-leading`) and Corollary 3.3 (`cor:td-conway`) of `ARXM-30128` give $\mathrm{td}(K) \ge 4 + 1 = 5$. Together with Step 1, **$\mathrm{td}(K) = 5$ exactly**.

Specializing $P_K(a, z)$ at $a = t^{-1}$ and $z = t^{1/2} - t^{-1/2}$ (so $z^2 = t - 2 + t^{-1}$ and $z^4 = t^2 - 4t + 6 - 4t^{-1} + t^{-2}$) gives:
- $(3t^{-2} - 2t^{-4} - t^{-6} + t^{-8})$
- $+ (t^2 - 1 - t^{-6})(t - 2 + t^{-1}) = t^3 - 2t^2 + t - t + 2 - t^{-1} - t^{-5} + 2t^{-6} - t^{-7} = t^3 - 2t^2 + 2 - t^{-1} - t^{-5} + 2t^{-6} - t^{-7}$
- $+ (-1 - t^{-2})(t^2 - 4t + 6 - 4t^{-1} + t^{-2}) = -t^2 + 4t - 7 + 8t^{-1} - 7t^{-2} + 4t^{-3} - t^{-4}$.

Summing term-by-term:
$$V_K(t) = t^{-8} - t^{-7} + t^{-6} - t^{-5} - 3 t^{-4} + 4 t^{-3} - 4 t^{-2} + 7 t^{-1} - 5 + 4 t - 3 t^2 + t^3.$$
*(This exact polynomial is also independently confirmed in `verify.py` by a brute-force $2^{13} = 8192$ Kauffman bracket state sum on the 13-crossing oriented planar diagram.)*

Hence $\max\deg_t V_K = 3$, $\min\deg_t V_K = -8$, and $\mathrm{sp}V_t(K) = 3 - (-8) = 11$, so $\lceil \mathrm{sp}V_t(K)/2 \rceil = 6 > 5 = \mathrm{td}(K)$.

#### Step 3: Primality, Genus, Non-Alternating Status, and Crossing Number
- **Genus:** Applying Seifert's algorithm to the standard $5$-column antiparallel pretzel diagram $P(-3,-3,-3,1,3)$ gives $c = 13$ crossings and $s = 2 + (3-1)+(3-1)+(3-1)+(1-1)+(3-1) = 10$ Seifert circles, so the canonical Seifert surface has Euler characteristic $\chi = 10 - 13 = -3$ and genus $g_{\mathrm{can}}(K) \le 2$. On the other hand, $4 = \deg_z \nabla_K \le 2g(K) \le 2 g_{\mathrm{can}}(K) \le 4$, so $g(K) = g_{\mathrm{can}}(K) = 2$. (Notice $\mathrm{sp}V_t(K) = 11 \ge 9 = 4g(K) + 1$, matching Jabłonowski's Proposition `prop:filters (iv)`.)
- **Primality:** Absorbing the single $+1$ integer twist into the Euler parameter expresses $K = P(-3,-3,-3,1,3)$ as the $4$-tangle Montesinos knot $M(1; (3,-1), (3,-1), (3,-1), (3,1))$, which has $r = 4 \ge 3$ non-integer rational tangles of denominators $\alpha_i = 3 \ge 2$. By Lickorish's prime-tangle theorem (*Trans. AMS* **267** (1981), Theorem 1; see also Boileau–Zieschang 1985), every Montesinos link with at least three non-integer rational tangles is **prime**.
- **Non-alternating and $c(K) \in \{12, 13\}$:** By the Kauffman–Murasugi–Thistlethwaite theorem (1987), the Jones polynomial of any alternating knot has strictly alternating signs (no consecutive coefficients of the same sign), and $\mathrm{sp}V_t(K) < c(K)$ for every prime non-alternating knot. In $V_K(t)$, the coefficients of $t^{-5}$ and $t^{-4}$ are $-1$ and $-3$ (both negative), so $K$ is non-alternating, whence $c(K) \ge \mathrm{sp}V_t(K) + 1 = 12$. Since the standard pretzel diagram has $13$ crossings, $c(K) \in \{12, 13\}$. Thus $K$ lies within the $13$-crossing prime table `NewDB5` of `ARXM-30128` (among the $1{,}759$ unresolved rows where the upper endpoint $U_{\mathrm{td}}$ exceeded $5$). $\square$

---

## 5. Main Theorem B: 4-Parameter Infinite Family of Prime Counterexamples

For any integers $a_1, a_2, a_3, b \ge 1$, set $p_i := 2a_i + 1 \ge 3$ ($i = 1, 2, 3$), $q := 2b + 1 \ge 3$, and define the $5$-strand pretzel knot
$$K(a_1, a_2, a_3, b) := P(-p_1, -p_2, -p_3, 1, q).$$

### Theorem B
For every $(a_1, a_2, a_3, b) \in \mathbb{Z}_{\ge 1}^4$, let $K = K(a_1, a_2, a_3, b)$. Then:
1. $K$ is a prime knot with $g(K) = g_{\mathrm{can}}(K) = 2$, $\deg_z P_K = 4$, and Conway leading coefficient $[z^4]\nabla_K(z) = -a_1 a_2 a_3 (b + 1) \le -2$ (hence $\mathrm{td}(K) \ge 5$).
2. Its Jones polynomial has exact extreme degrees $\max\deg_t V_K(t) = q = 2b + 1$ and $\min\deg_t V_K(t) = -(p_1 + p_2 + p_3 - 1) = -2(a_1 + a_2 + a_3 + 1)$, so its exact Jones span is
   $$\mathrm{sp}V_t(K) = p_1 + p_2 + p_3 + q - 1 = 2(a_1 + a_2 + a_3 + b) + 3.$$
3. Its skein tree depth satisfies
   $$\mathrm{td}(K) \le a_1 + a_2 + a_3 + b + 1 = \frac{p_1 + p_2 + p_3 + q - 2}{2}.$$
4. Consequently, **every** member of this $4$-parameter infinite family of prime knots violates Candidate `(c7)`:
   $$\left\lceil \frac{\mathrm{sp}V_t(K)}{2} \right\rceil = a_1 + a_2 + a_3 + b + 2 > a_1 + a_2 + a_3 + b + 1 \ge \mathrm{td}(K).$$

### Proof of Theorem B

#### Part 1: Closed-Form Kauffman Bracket and Exact Jones Span
Work in the Kauffman bracket ring $\mathbb{Z}[A^{\pm 1}]$ with loop value $d := -A^2 - A^{-2}$, where $V_L(t) = ((-A^3)^{-w} \langle L \rangle)|_{A = t^{-1/4}}$ for a diagram of writhe $w$. In the $2$-tangle Kauffman skein module spanned by the horizontal tangle $H$ and vertical tangle $V$:
- A single positive crossing ($p = +1$, NW–SE over NE–SW) has $A$-smoothing $H$ and $B$-smoothing $V$, so $T_1 = A H + A^{-1} V$; a single negative crossing has $T_{-1} = A^{-1} H + A V$.
- Under **vertical** composition (stacking crossings inside one column), $V$ is the identity and $H^2 = d H$. Writing $T_n = h_n(A) H + v_n(A) V$ for $n \ge 1$, the recursion $T_n = T_1 \circ_v T_{n-1}$ gives $v_n = A^{-1} v_{n-1}$ and $h_n = A v_{n-1} + (A d + A^{-1}) h_{n-1} = A v_{n-1} - A^3 h_{n-1}$ (using $A d + A^{-1} = -A^3$). By immediate induction on $n \ge 1$:
  $$v_n(A) = A^{-n}, \qquad h_n(A) = \sum_{j=0}^{n-1} (-1)^j A^{2 - n + 4j},$$
  and for negative twists ($n \ge 1$), symmetry $A \leftrightarrow A^{-1}$ gives $v_{-n}(A) = v_n(A^{-1}) = A^n$ and $h_{-n}(A) = h_n(A^{-1})$.
- Under **horizontal** composition (joining columns $1, \dots, k$ side-by-side), $H$ is the identity and $V^2 = d V$. Consider the ring homomorphism $\varphi : \mathbb{Z}[A^{\pm 1}][V]/(V^2 - dV) \to \mathbb{Z}[A^{\pm 1}] \times \mathbb{Z}[A^{\pm 1}]$ sending $h H + v V \mapsto (h,\; h + d v)$. Since $d$ is a non-zero-divisor in $\mathbb{Z}[A^{\pm 1}]$, $\varphi$ is injective and recovers $H_{\mathrm{tot}} = \prod_{i=1}^k h_{p_i}$ and $d\,V_{\mathrm{tot}} = \prod_{i=1}^k g_{p_i} - \prod_{i=1}^k h_{p_i}$, where $g_p := h_p + d v_p$.
- Numerator closure connects top-left to top-right and bottom-left to bottom-right of the total tangle, turning $H$ into $2$ loops (factor $d$, since normalized so $1$ loop $= 1$) and $V$ into $1$ loop (factor $1$). Hence $\langle P(p_1, \dots, p_k) \rangle = d H_{\mathrm{tot}} + V_{\mathrm{tot}}$, multiplying by $d$ yields the exact polynomial identity in $\mathbb{Z}[A^{\pm 1}]$:
  $$d \cdot \langle P(p_1, \dots, p_k) \rangle = (d^2 - 1) \prod_{i=1}^k h_{p_i}(A) + \prod_{i=1}^k g_{p_i}(A).$$

Now compute the exact extreme $A$-degrees and extreme coefficients of every factor for odd $n \ge 3$ and for $n = 1$:
- $d^2 - 1 = A^4 + 1 + A^{-4}$: max $A$-deg $+4$ (coeff $+1$), min $A$-deg $-4$ (coeff $+1$).
- $h_1 = A$ (max $=$ min $= +1$, coeff $+1$); $g_1 = A + (-A^2 - A^{-2})A^{-1} = -A^{-3}$ (exact monomial, max $=$ min $= -3$, coeff $-1$).
- For odd $n \ge 3$: in $h_n = \sum_{j=0}^{n-1} (-1)^j A^{2 - n + 4j}$, the exponents strictly increase from $2 - n$ ($j = 0$, coeff $+1$) to $3n - 2$ ($j = n - 1$ even, coeff $+1$).
- For odd $n \ge 3$: $d v_n = (-A^2 - A^{-2}) A^{-n} = -A^{2-n} - A^{-n-2}$ cancels the $j = 0$ term $+A^{2-n}$ of $h_n$, leaving
  $$g_n(A) = -A^{-n-2} + \sum_{j=1}^{n-1} (-1)^j A^{2 - n + 4j}.$$
  Since $n \ge 3$ implies $n - 1 \ge 2$ and $-n - 2 < 6 - n < \dots < 3n - 2$, $g_n$ has max $A$-deg $3n - 2$ (coeff $+1$) and min $A$-deg $-n - 2$ (coeff $-1$).
- Substituting $A \mapsto A^{-1}$ for $-n$ ($n \ge 3$ odd):
  - $h_{-n}$: max $A$-deg $n - 2$ (coeff $+1$), min $A$-deg $2 - 3n$ (coeff $+1$).
  - $g_{-n}$: max $A$-deg $n + 2$ (coeff $-1$), min $A$-deg $2 - 3n$ (coeff $+1$).

Evaluate both terms of $d \langle K \rangle = T_1 + T_2$ for $K = P(-p_1, -p_2, -p_3, 1, q)$ ($p_1, p_2, p_3, q \ge 3$ odd):
- $T_1 = (d^2 - 1) h_{-p_1} h_{-p_2} h_{-p_3} h_1 h_q$:
  $$\max\deg_A T_1 = 4 + (p_1 - 2) + (p_2 - 2) + (p_3 - 2) + 1 + (3q - 2) = p_1 + p_2 + p_3 + 3q - 3,$$
  $$\min\deg_A T_1 = -4 + (2 - 3p_1) + (2 - 3p_2) + (2 - 3p_3) + 1 + (2 - q) = -3(p_1 + p_2 + p_3) - q + 5.$$
- $T_2 = g_{-p_1} g_{-p_2} g_{-p_3} g_1 g_q$:
  $$\max\deg_A T_2 = (p_1 + 2) + (p_2 + 2) + (p_3 + 2) + (-3) + (3q - 2) = p_1 + p_2 + p_3 + 3q + 1 \quad (\text{coeff } (-1)^3(-1)(+1) = +1),$$
  $$\min\deg_A T_2 = (2 - 3p_1) + (2 - 3p_2) + (2 - 3p_3) + (-3) + (-q - 2) = -3(p_1 + p_2 + p_3) - q + 1 \quad (\text{coeff } (+1)^3(-1)(-1) = +1).$$

Because $\max\deg_A T_2 = \max\deg_A T_1 + 4 > \max\deg_A T_1$ and $\min\deg_A T_2 = \min\deg_A T_1 - 4 < \min\deg_A T_1$, **no cancellation occurs at either extreme** of $T_1 + T_2 = d \langle K \rangle$. Since $d = -A^2 - A^{-2}$ has max $A$-deg $+2$ and min $A$-deg $-2$ (both with coeff $-1$), dividing in the integral domain $\mathbb{Z}[A^{\pm 1}]$ gives
$$\max\deg_A \langle K \rangle = p_1 + p_2 + p_3 + 3q - 1 \;\;(\text{coeff } -1), \qquad \min\deg_A \langle K \rangle = -3(p_1 + p_2 + p_3) - q + 3 \;\;(\text{coeff } -1).$$
By Lemma 3.1, the writhe is $w = -p_1 - p_2 - p_3 + 1 + q$ (an odd integer). Multiplying $\langle K \rangle$ by $(-A^3)^{-w} = -A^{-3w}$ shifts the extreme $A$-degrees to:
- $\max\deg_A ((-A^3)^{-w}\langle K \rangle) = (p_1 + p_2 + p_3 + 3q - 1) - 3(-p_1 - p_2 - p_3 + 1 + q) = 4(p_1 + p_2 + p_3 - 1)$ (coeff $+1$),
- $\min\deg_A ((-A^3)^{-w}\langle K \rangle) = (-3(p_1 + p_2 + p_3) - q + 3) - 3(-p_1 - p_2 - p_3 + 1 + q) = -4q$ (coeff $+1$).

Substituting $A = t^{-1/4}$ (so $A^4 = t^{-1}$) gives
$$\max\deg_t V_K(t) = q, \qquad \min\deg_t V_K(t) = -(p_1 + p_2 + p_3 - 1),$$
and therefore
$$\mathrm{sp}V_t(K) = q + (p_1 + p_2 + p_3 - 1) = p_1 + p_2 + p_3 + q - 1 = 2(a_1 + a_2 + a_3 + b) + 3.$$

#### Part 2: Constructive Skein Tree Depth Upper Bound $\mathrm{td}(K) \le a_1 + a_2 + a_3 + b + 1$
We prove three nested bounds for odd parameters $p_i = 2a_i + 1$ ($a_i \ge 0$) and $q = 2b + 1$ ($b \ge 1$), using Lemma 3.2 throughout:

- **Sublemma B1 (3-column):** For all $a \ge 0$ and $b \ge 1$, $\mathrm{td}(P(-(2a+1), 1, 2b+1)) \le a + b + 1$.
  *Proof by induction on $a$:* For $a = 0$, $P(-1, 1, q) \cong P(q) = U_1$ (by Lemma 3.2(3),(4)), so $\mathrm{td} = 0 \le b + 1$. For $a \ge 1$, resolve one crossing in column 0 ($-(2a+1)$): switching gives $P(-(2(a-1)+1), 1, q)$ of depth $\le (a-1) + b + 1 = a + b$ by IH; smoothing gives $P(1, q)$ of depth $\le (1 + 2b + 1)/2 = b + 1 \le a + b$ by Lemma 3.2(4). Hence $\mathrm{td} \le 1 + a + b = a + b + 1$. $\square$

- **Sublemma B2 (4-column):** For all $a_1, a_2 \ge 0$ and $b \ge 1$,
  $$\mathrm{td}\big(P(-(2a_1+1), -(2a_2+1), 1, 2b+1)\big) \le \begin{cases} a_2 + b & \text{if } a_1 = 0, \\ a_1 + a_2 + b + 1 & \text{if } a_1 \ge 1. \end{cases}$$
  *Proof:* First treat $a_1 = 0$ by induction on $a_2 \ge 0$: for $a_2 = 0$, $P(-1, -1, 1, q) \cong P(-1, q)$ (R2 cancellation of adjacent $(-1, 1)$), whose depth is $\le (q - 1)/2 = b$ by Lemma 3.2(4). For $a_2 \ge 1$, resolve col 1 ($-(2a_2+1)$): switching gives $P(-1, -(2(a_2-1)+1), 1, q)$ of depth $\le a_2 - 1 + b$ by IH; smoothing gives $P(-1, 1, q) \cong U_1$ of depth $0$. Thus $\mathrm{td} \le 1 + (a_2 - 1 + b) = a_2 + b$.
  Now treat $a_1 \ge 1$ by induction on $a_1$: resolve col 0 ($-(2a_1+1)$). Switching gives $P(-(2(a_1-1)+1), -(2a_2+1), 1, q)$, which has depth $\le a_2 + b \le a_1 + a_2 + b$ if $a_1 = 1$, and $\le (a_1 - 1) + a_2 + b + 1 = a_1 + a_2 + b$ if $a_1 \ge 2$ (by IH). Smoothing gives $P(-(2a_2+1), 1, q)$, whose depth is $\le a_2 + b + 1 \le a_1 + a_2 + b$ by Sublemma B1 (since $a_1 \ge 1$). Hence $\mathrm{td} \le 1 + (a_1 + a_2 + b) = a_1 + a_2 + b + 1$. $\square$

- **Sublemma B3 (5-column):** For all $a_1, a_2, a_3 \ge 0$ and $b \ge 1$,
  $$\mathrm{td}\big(P(-(2a_1+1), -(2a_2+1), -(2a_3+1), 1, 2b+1)\big) \le a_1 + a_2 + a_3 + b + 1.$$
  *Proof by induction on $s := a_1 + a_2 + a_3 \ge 0$:*
  - Base $s = 0$: $P(-1, -1, -1, 1, q) \cong P(-1, -1, q)$ (adjacent $(-1, 1)$ R2 cancellation). Resolving col 0 ($-1$): switching gives $P(1, -1, q) \cong P(q) = U_1$ (depth $0$); smoothing gives $P(-1, q)$ (depth $\le b$ by Lemma 3.2(4)). Thus $\mathrm{td} \le b + 1$.
  - Case $a_1 \ge 1$: Resolve col 0 ($-(2a_1+1)$). Switching decreases $a_1$ by $1$ (depth $\le a_1 + a_2 + a_3 + b$ by IH); smoothing gives $P(-p_2, -p_3, 1, q)$ of depth $\le a_2 + a_3 + b + 1 \le a_1 + a_2 + a_3 + b$ by Sublemma B2 (since $a_1 \ge 1$). Thus $\mathrm{td} \le a_1 + a_2 + a_3 + b + 1$.
  - Case $a_1 = 0, a_2 \ge 1$: Resolve col 1 ($-(2a_2+1)$). Switching decreases $a_2$ by $1$ (depth $\le a_2 + a_3 + b$ by IH); smoothing gives $P(-1, -p_3, 1, q)$ of depth $\le a_3 + b \le a_2 + a_3 + b$ by the $a_1 = 0$ case of Sublemma B2. Thus $\mathrm{td} \le a_2 + a_3 + b + 1$.
  - Case $a_1 = a_2 = 0, a_3 \ge 1$: Resolve col 2 ($-(2a_3+1)$). Switching decreases $a_3$ by $1$ (depth $\le a_3 + b$ by IH); smoothing gives $P(-1, -1, 1, q) \cong P(-1, q)$ of depth $\le b \le a_3 + b$. Thus $\mathrm{td} \le a_3 + b + 1$. $\square$

#### Part 3: Exact Conway Leading Term, Genus, Primality, and Violation of `(c7)`
Under the Conway skein relation $\nabla(L_+) - \nabla(L_-) = z \nabla(L_0)$ with $\nabla(U_1) = 1$, $\nabla(U_2) = 0$:
1. $\nabla_{P(1, 2b+1)}(z) = (b+1) z$ (by induction on $b \ge -1$: switching reduces $b$ by $1$, smoothing gives $U_1$).
2. $\nabla_{P(-(2a+1), 1, 2b+1)}(z) = 1 - a(b+1) z^2$ (by induction on $a \ge 0$: base $a=0$ is $U_1$; at a negative crossing, $\nabla(L_-) = \nabla(L_+) - z \nabla(L_0)$ adds $-(b+1) z^2$).
3. For $P(-1, -(2a_2+1), 1, 2b+1)$, induction on $a_2 \ge 0$ (base $P(-1, 2b+1)$ has $\nabla = b z$; smoothing gives $U_1$) gives $\nabla = (b - a_2) z$ (degree $\le 1$). Then for $P(-(2a_1+1), -(2a_2+1), 1, 2b+1)$, induction on $a_1 \ge 0$ (smoothing gives $P(-(2a_2+1), 1, 2b+1)$) adds $-z(1 - a_2(b+1)z^2)$ at each step, yielding $\deg_z \nabla \le 3$ and $[z^3]\nabla = a_1 a_2 (b+1)$.
4. For $P(-1, -(2a_2+1), -(2a_3+1), 1, 2b+1)$, induction on $a_3 \ge 0$ (base $a_3=0$ cancels $(-1,1)$ to a $3$-column pretzel of canonical genus $1$, so $\deg_z \nabla \le 2$; smoothing gives $P(-1, -(2a_2+1), 1, 2b+1)$ of degree $\le 1$) gives $\deg_z \nabla \le 2$. Finally, induction on $a_1 \ge 0$ for $K(a_1, a_2, a_3, b)$ (smoothing gives $P(-p_2, -p_3, 1, q)$) adds $-z \nabla_{P(-p_2, -p_3, 1, q)}$ at each step, giving
   $$\deg_z \nabla_K = 4, \qquad [z^4]\nabla_K(z) = -a_1 a_2 a_3 (b + 1) \le -2.$$

Since the $5$-column pretzel diagram has canonical genus $2$, $4 = \deg_z \nabla_K \le 2g(K) \le 2g_{\mathrm{can}}(K) \le 4$ gives $g(K) = g_{\mathrm{can}}(K) = 2$, and Morton's bound gives $4 = \deg_z \nabla_K \le \deg_z P_K \le 2g_{\mathrm{can}}(K) = 4$, so $\deg_z P_K = 4$. By Corollary `cor:td-conway`, $|[z^4]\nabla_K| \ge 2$ implies $\mathrm{td}(K) \ge 5$. Primality follows identically from Lickorish (1981) because $K(a_1,a_2,a_3,b) = M(1; (2a_1+1,-1), (2a_2+1,-1), (2a_3+1,-1), (2b+1,1))$ has four non-integer rational tangles of denominators $\ge 3$. Finally, comparing Parts 1 and 2 gives $\lceil \mathrm{sp}V_t(K)/2 \rceil = a_1 + a_2 + a_3 + b + 2 > a_1 + a_2 + a_3 + b + 1 \ge \mathrm{td}(K)$. $\square$

---

## 6. Main Theorem C: Unbounded Linear Gap via Connected Sums

### Lemma 6.1 (Subadditivity of Skein Tree Depth under Connected Sum)
For any two oriented knots $K_1, K_2$, $\mathrm{td}(K_1 \# K_2) \le \mathrm{td}(K_1) + \mathrm{td}(K_2)$.

**Proof.**
Represent $K_1 \# K_2$ as a diagram $D_1 \# D_2$ formed by joining a diagram $D_1$ of $K_1$ (realizing an optimal skein tree $T_1$ of depth $d_1 = \mathrm{td}(K_1)$) and a diagram $D_2$ of $K_2$ (realizing an optimal skein tree $T_2$ of depth $d_2 = \mathrm{td}(K_2)$) inside two disjoint disks $B_1, B_2$ connected by a pair of antiparallel arcs. Carry out the resolutions of $T_1$ inside $B_1$ (leaving $B_2$ untouched, treating $B_2$ as a single local bead on an arc of $D_1$, which commutes with all Reidemeister moves outside $B_2$). Every leaf of $T_1$ is an $r$-component unlink $U_r$ in which exactly one component contains the local summand $D_2$ and the remaining $r - 1$ components are split unknotted circles (i.e., $D_2 \sqcup U_{r-1}$). Now attach a copy of $T_2$ at each leaf of $T_1$, resolving $D_2$ inside $B_2$ while leaving the $r - 1$ split unknots untouched; every resulting leaf is an unlink $U_{r' + r - 1}$. The composite tree is a valid oriented binary skein tree for $K_1 \# K_2$ of depth $d_1 + d_2$. $\square$

### Theorem C
Let $K = P(-3, -3, -3, 1, 3)$, and for each $m \ge 1$ let $K^{\# m}$ denote the $m$-fold connected sum of $K$. Then:
1. $\mathrm{sp}V_t(K^{\# m}) = 11 m$.
2. $4 m + 1 \le \mathrm{td}(K^{\# m}) \le 5 m$.
3. The violation gap against Candidate `(c7)` grows linearly without bound:
   $$\left\lceil \frac{\mathrm{sp}V_t(K^{\# m})}{2} \right\rceil - \mathrm{td}(K^{\# m}) \ge \left\lceil \frac{11 m}{2} \right\rceil - 5 m = \left\lceil \frac{m}{2} \right\rceil \xrightarrow{m \to \infty} +\infty,$$
   with ratio $\mathrm{sp}V_t(K^{\# m}) / \mathrm{td}(K^{\# m}) \ge 11/5 = 2.2$ for all $m \ge 1$.

**Proof.**
Since $V_{K_1 \# K_2}(t) = V_{K_1}(t) V_{K_2}(t)$ over the integral domain $\mathbb{Z}[t^{\pm 1}]$, $\mathrm{sp}V_t(K^{\# m}) = m\,\mathrm{sp}V_t(K) = 11m$. By Lemma 6.1 and Theorem A, $\mathrm{td}(K^{\# m}) \le m\,\mathrm{td}(K) = 5m$. For the lower bound, multiplicativity of HOMFLY--PT and Conway polynomials gives $\deg_z P_{K^{\# m}} = 4m$ and $[z^{4m}]\nabla_{K^{\# m}} = (-2)^m \notin \{1, -1\}$, so Corollary `cor:td-conway` gives $\mathrm{td}(K^{\# m}) \ge 4m + 1$. Item (3) follows immediately. $\square$

---

## 7. Main Theorem D: Universal Replacement Bounds & Exact Depth-2 Boundary

Candidate `(c7)` conjectured $\mathrm{sp}V_t(K) \le 2\,\mathrm{td}(K)$. We establish the sharp boundary at $\mathrm{td}(K) \le 2$ and the unconditional universal replacement inequality for all knots and links.

### Theorem D
1. **Universal link degree bounds:** For every $c$-component oriented link $L$ ($c \ge 1$),
   $$\max\deg_t V_L(t) \le 2\,\mathrm{td}(L) + \frac{c - 1}{2}, \qquad \min\deg_t V_L(t) \ge -2\,\mathrm{td}(L) - \frac{c - 1}{2},$$
   and hence $\mathrm{sp}V_t(L) \le 4\,\mathrm{td}(L) + c - 1$.
2. **Universal knot replacement inequality:** For every non-trivial knot $K$ (so $c = 1$ and $\mathrm{td}(K) \ge 2$),
   $$\mathrm{sp}V_t(K) \le 4\,\mathrm{td}(K) - 2, \qquad \text{equivalently} \qquad \left\lceil \frac{\mathrm{sp}V_t(K) + 2}{4} \right\rceil \le \mathrm{td}(K).$$
3. **Exact boundary at $\mathrm{td} \le 2$:** Candidate `(c7)` **holds** for every knot $K$ with $\mathrm{td}(K) \le 2$:
   - If $\mathrm{td}(K) \le 1$, then $V_K(t) = 1$ and $\mathrm{sp}V_t(K) = 0$.
   - If $\mathrm{td}(K) = 2$, then $V_K(t) \in \{1,\; t + t^3 - t^4,\; t^{-1} + t^{-3} - t^{-4},\; t^{-2} - t^{-1} + 1 - t + t^2\}$, so $\mathrm{sp}V_t(K) \le 4 = 2\,\mathrm{td}(K)$ (attained with equality by the figure-eight knot $4_1$).
4. **Sharpness of the one-sided bound:** For every $m \ge 1$, the connected sum $T(2,3)^{\# m}$ has $\mathrm{td}(T(2,3)^{\# m}) = 2m$ and $\max\deg_t V_{T(2,3)^{\# m}}(t) = 4m = 2\,\mathrm{td}(T(2,3)^{\# m})$.
5. **Asymptotic ratio bracket:** Defining $C^* := \sup_{K \ne U_1} \mathrm{sp}V_t(K)/\mathrm{td}(K)$, we have unconditionally
   $$\frac{11}{5} = 2.2 \le C^* \le 4.$$

### Proof of Theorem D
**Proof of (1).** Induct on $d = \mathrm{td}(L) \ge 0$.
- Base $d = 0$: $L = U_c$, $V_{U_c}(t) = (-t^{1/2} - t^{-1/2})^{c-1}$, which has $\max\deg_t = (c-1)/2$ and $\min\deg_t = -(c-1)/2$.
- Step $d \ge 1$: Resolving the root crossing of an optimal depth-$d$ skein tree gives a switch child $L_{\mathrm{sw}}$ with $c$ components and $\mathrm{td}(L_{\mathrm{sw}}) \le d - 1$, and a smoothing child $L_0$ with $c_0 \in \{c - 1, c + 1\}$ components and $\mathrm{td}(L_0) \le d - 1$.
  - If the root crossing is positive: $V_L(t) = t^2 V_{L_{\mathrm{sw}}}(t) + (t^{3/2} - t^{1/2}) V_{L_0}(t)$. By IH:
    $$\max\deg_t(t^2 V_{L_{\mathrm{sw}}}) \le 2 + 2(d-1) + \frac{c-1}{2} = 2d + \frac{c-1}{2},$$
    $$\max\deg_t((t^{3/2} - t^{1/2}) V_{L_0}) \le \frac{3}{2} + 2(d-1) + \frac{(c+1)-1}{2} = 2d + \frac{c-1}{2};$$
    $$\min\deg_t(t^2 V_{L_{\mathrm{sw}}}) \ge 2 - 2(d-1) - \frac{c-1}{2} = 4 - 2d - \frac{c-1}{2} > -2d - \frac{c-1}{2},$$
    $$\min\deg_t((t^{3/2} - t^{1/2}) V_{L_0}) \ge \frac{1}{2} - 2(d-1) - \frac{c}{2} = 2 - 2d - \frac{c-1}{2} > -2d - \frac{c-1}{2}.$$
  - If the root crossing is negative: $V_L(t) = t^{-2} V_{L_{\mathrm{sw}}}(t) - (t^{-1/2} - t^{-3/2}) V_{L_0}(t)$, which is symmetric under $t \leftrightarrow t^{-1}$ (swapping $\max\deg_t$ and $-\min\deg_t$).

**Proof of (2).** For a knot ($c = 1$) with $\mathrm{td}(K) = d \ge 1$, up to mirroring ($t \mapsto t^{-1}$, which preserves both $\mathrm{sp}V_t$ and $\mathrm{td}$), assume the root crossing of an optimal depth-$d$ tree is positive. From the inequalities just established at the root with $c = 1$:
$$\max\deg_t V_K(t) \le 2d, \qquad \min\deg_t V_K(t) \ge \min(4 - 2d,\; 2 - 2d) = 2 - 2d.$$
Subtracting yields $\mathrm{sp}V_t(K) \le 2d - (2 - 2d) = 4d - 2$. (Notice also that in the abstract skein-tree recursion at $d = 3$, this bound $4(3) - 2 = 10$ is algebraically tight!)

**Proof of (3).**
- *Depth $\le 1$ knots:* If $J$ is a $1$-component knot with $\mathrm{td}(J) = 1$, its switch child is $U_1$ ($V = 1$) and its smoothing child is $U_2$ ($V = -t^{1/2} - t^{-1/2}$). For a positive root, $V_J = t^2(1) + (t^{3/2} - t^{1/2})(-t^{1/2} - t^{-1/2}) = t^2 + (1 - t^2) = 1$; for a negative root, $V_J = t^{-2}(1) - (t^{-1/2} - t^{-3/2})(-t^{1/2} - t^{-1/2}) = t^{-2} + (1 - t^{-2}) = 1$.
- *Depth $\le 1$, $2$-component links:* If $L_0$ is a $2$-component link with $\mathrm{td}(L_0) = 1$, its switch child is $U_2$ and its smoothing child is $U_1$ ($V = 1$) or $U_3$ ($V = t + 2 + t^{-1}$). Evaluating the $2 \times 2 = 4$ combinations:
  - Positive root, $U_3$: $t^2(-t^{1/2}-t^{-1/2}) + (t^{3/2}-t^{1/2})(t+2+t^{-1}) = -t^{1/2} - t^{-1/2}$.
  - Negative root, $U_3$: $t^{-2}(-t^{1/2}-t^{-1/2}) - (t^{-1/2}-t^{-3/2})(t+2+t^{-1}) = -t^{1/2} - t^{-1/2}$.
  - Positive root, $U_1$: $t^2(-t^{1/2}-t^{-1/2}) + (t^{3/2}-t^{1/2})(1) = -t^{5/2} - t^{1/2}$.
  - Negative root, $U_1$: $t^{-2}(-t^{1/2}-t^{-1/2}) - (t^{-1/2}-t^{-3/2})(1) = -t^{-5/2} - t^{-1/2}$.
- *Depth $2$ knots:* Assuming WLOG a positive root crossing, $V_K = t^2(1) + (t^{3/2} - t^{1/2}) V_{L_0}$ where $V_{L_0} \in \{-t^{1/2}-t^{-1/2},\; -t^{5/2}-t^{1/2},\; -t^{-5/2}-t^{-1/2}\}$, giving respectively $1$ ($\mathrm{sp}V_t = 0$), $t + t^3 - t^4$ ($\mathrm{sp}V_t = 3$), and $t^{-2} - t^{-1} + 1 - t + t^2$ ($\mathrm{sp}V_t = 4$). Including the negative-root mirror $t^{-1} + t^{-3} - t^{-4}$ completes the classification; in every case $\mathrm{sp}V_t(K) \le 4 = 2\,\mathrm{td}(K)$.

**Proof of (4) & (5).** For $T(2,3)$, $V_{T(2,3)}(t) = t + t^3 - t^4$ and $\mathrm{td}(T(2,3)) = 2$, $g(T(2,3)) = 1$. By additivity of genus, $g(T(2,3)^{\# m}) = m$, so Scharlemann–Thompson gives $\mathrm{td}(T(2,3)^{\# m}) \ge 2m$, while Lemma 6.1 gives $\mathrm{td}(T(2,3)^{\# m}) \le 2m$, hence $\mathrm{td}(T(2,3)^{\# m}) = 2m$, and $\max\deg_t V_{T(2,3)^{\# m}} = 4m = 2\,\mathrm{td}$. Combining Theorem C (ratio $\ge 11/5$) and Part (2) (ratio $\le 4 - 2/\mathrm{td} < 4$) yields $11/5 \le C^* \le 4$. $\square$

---

## 8. Lean 4 + Mathlib Formalization Blueprint

Every algebraic and combinatorial core of Theorems A–D maps cleanly onto existing Mathlib 4 modules (`Mathlib.Algebra.Polynomial.Laurent`, `Mathlib.Data.Finset.Basic`, `Mathlib.Tactic`):

1. **`SkeinTree.lean` (Universal Replacement Bounds — Theorem D):**
   - Define `inductive SkeinTree : Nat -> Type` parameterized by component count `c : Nat` with constructors `leaf (c : Nat)` and `node (sgn : Bool) (c c0 : Nat) (h : c0 = c + 1 \/ c0 + 1 = c) (sw : SkeinTree c) (sm : SkeinTree c0)`.
   - Define `SkeinTree.depth : SkeinTree c -> Nat` and `SkeinTree.jones : SkeinTree c -> LaurentPolynomial Int` (in variable $q = t^{1/2}$, avoiding half-integer exponents!).
   - Prove `theorem jones_degree_bounds` (Theorem D(1)–(2)) by structural induction on `SkeinTree` using `LaurentPolynomial.degree` and `LaurentPolynomial.antidegree` (via `AddMonoidAlgebra.support`).
   - Prove `theorem depth_le_two_span_le_four` (Theorem D(3)) by finite case split (`decide` / `ring` over `LaurentPolynomial Int`).

2. **`PretzelBracket.lean` (Exact Closed-Form Jones Span — Theorems A & B):**
   - Define `hPoly (n : Int) : LaurentPolynomial Int`, `vPoly (n : Int) : LaurentPolynomial Int`, `gPoly (n : Int) := hPoly n + dPoly * vPoly n`, and `pretzelBracket (ps : List Int) : LaurentPolynomial Int`.
   - Prove `theorem pretzel_bracket_closed_form`: `dPoly * pretzelBracket ps = (dPoly^2 - 1) * (ps.map hPoly).prod + (ps.map gPoly).prod` by list induction on `ps`.
   - Prove `theorem extreme_degrees_family` for `ps = [-(2*a1+1), -(2*a2+1), -(2*a3+1), 1, 2*b+1]` ($a_1, a_2, a_3, b \ge 1$) showing exact `maxDeg` and `minDeg` of `T1` and `T2` with zero cancellation, yielding `jonesSpan = 2*(a1 + a2 + a3 + b) + 3`.

3. **`PretzelTree.lean` (Constructive Skein Trees & Exact Depth 5 — Theorems A & B):**
   - Define the combinatorial pretzel skein-relation predicate `PretzelStep` encoding Lemma 3.2 (crossing switch, column deletion, adjacent $(+1,-1)$ cancellation, and $k \le 2$ unlinks).
   - Construct explicit `k1111Tree : SkeinTree 1` of depth `5`, prove `k1111Tree.depth = 5`, verify `k1111Tree.jones = expectedV` by `decide` / `norm_num`, and construct `familyTree (a1 a2 a3 b : Nat)` proving `depth <= a1 + a2 + a3 + b + 1` by well-founded recursion on `a1 + a2 + a3`.
   - Formalize `homfly_leading_obstruction` (Theorem 3.1 of `ARXM-30128`) on `SkeinTree` and deduce `td(K) = 5` from `[z^4] nabla_K = -2`.

4. **Verification Script:** [verify.py]() independently executes all brute-force state sums ($2^{13} = 8192$ states), node-by-node skein tree checks, HOMFLY--PT/Conway specializations, the 81-knot test grid of the 4-parameter prime family, connected sums $K^{\# m}$ ($m = 1 \dots 10$), and exhaustive abstract skein-tree enumeration for depths $\le 3$ under `python -O -W error` (exit code 0).

---

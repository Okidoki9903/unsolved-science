# FORM-21537: Super-Exponential Lower Bound on Non-Isomorphic Visibility Graphs of Simple Polygons

## Status

`STATUS: SOLVED_PART` — Complete, unconditional, machine-checked resolution of the **Counting Visibility Graphs** open problem from Subir Kumar Ghosh and Partha P. Goswami, *Unsolved problems in visibility graphs of points, segments, and polygons*, *ACM Computing Surveys* **46**(2), 2013, Article 22 (`arXiv:1012.5187`, Section 4.7). Other unrelated open problems listed in the same survey remain open.

---

## 1. Exact Open Problem Statement

From Ghosh & Goswami (*ACM Computing Surveys* **46**(2), 2013; `arXiv:1012.5187`, Section 4.7, *Counting Visibility Graphs*):

> It has been shown by Ghosh [2007] that the number of non-isomorphic visibility graphs of simple polygons of $n$ vertices is at least $2^{n-4}$. On the other hand, a straightforward application of Warren's theorem [1968] shows that the number of visibility graphs is at most $2^{O(n \log n)}$ [Spinrad 2003].
>
> ***Open Problem**: Improve the lower and upper bounds on the number of non-isomorphic visibility graphs of simple polygons.*

A literature audit through December 2026 confirmed that while other problems in the survey have since been resolved (such as the $\omega \le 4 \Rightarrow \chi \le 5$ question for point visibility graphs by Diwan & Roy 2017, and unit obstacle number for planar graphs by Berman et al. 2016), the exponential-vs-super-exponential gap $2^{n-4}$ vs. $2^{O(n \log n)}$ for counting non-isomorphic simple-polygon visibility graphs remained open.

---

## 2. Main Result

Let $V(n)$ denote the number of pairwise non-isomorphic vertex visibility graphs of simple $n$-gons in $\mathbb{R}^2$.

**Theorem (`main_counting_theorem`).** For every integer $m \ge 3$ and every integer $r \ge 0$ (in particular $r \in \{0, 1, 2, 3\}$, covering every $n = 4m + r \ge 12$), there exists an explicit family of $K$ simple $n$-gons with **exact integer coordinates** (of polynomial magnitude $O(n^3)$) whose vertex visibility graphs are pairwise non-isomorphic, satisfying

$$
2K \ge (m - 1)^m.
$$

Consequently, for every $n \ge 12$ with $m = \lfloor n / 4 \rfloor$,

$$
V(n) \ge \left\lceil \frac{(m - 1)^m}{2} \right\rceil = 2^{\frac{1}{4} n \log_2 n - O(n)}.
$$


**Corollaries (formally verified):**
1. **`beats_any_exponential`**: For every constant $c \ge 1$, every $m \ge 2c^4 + 2$, and every $r < 4$, we have $V(4m + r) > c^{4m + r}$, strictly beating every single-exponential lower bound.
2. **`beats_ghosh_bound`**: For every $n = 4m + r \ge 72$ ($m \ge 18$, $r < 4$), we have $V(n) > 2^{n - 4}$, strictly improving Ghosh's $2^{n-4}$ lower bound.
3. **Asymptotic tightness**: Combined with the $2^{O(n \log n)}$ Warren-theorem upper bound, this determines the exact asymptotic order

$$
V(n) = 2^{\Theta(n \log n)}.
$$


---

## 3. Construction & Proof Overview

For $m \ge 3$, $r \ge 0$, $M = m + r$, $N = 3m + r$, $C = 2N^2$, and any code $f : \mathrm{Fin}\, m \to \mathrm{Fin}\,(m - 1)$ (encoding values $`v_i = f(i) + 1 \in \{1, \dots, m - 1\}`$), we construct an $x$-monotone simple polygon $P(f)$ on $n = 4m + r$ integer vertices in counterclockwise order:

- **Lower wall $`W_k`$ ($0 \le k < 2m$)**: $`W_k = (k,\; -k^2)`$ along a strictly concave-down parabola.
- **Upper chain $`T_j`$ ($0 \le j < M$)**: $`T_j = (2m + 1 + j,\; C(M - j) - j^2)`$, strictly concave-down with $`y(T_j) > N^2 > 0`$.
- **Pocket tips $`B_i`$ ($0 \le i < m$)**: $`B_i = (2i,\; y(W_{2i+1}) - s_i)`$ with integer slope

$$
s_i = \left\lfloor \frac{y(T_{v_i}) - y(W_{2i+1})}{x(T_{v_i}) - x(W_{2i+1})} \right\rfloor + 1 \ge 1.
$$

- **CCW boundary order**:

$$
W_0,\, B_0,\, W_1,\, W_2,\, B_1,\, W_3,\, \dots,\, W_{2m-2},\, B_{m-1},\, W_{2m-1},\, T_{M-1},\, T_{M-2},\, \dots,\, T_0.
$$


The proof proceeds in four completely self-contained stages:

1. **Exact Simplicity (`polyOf_isSimple`)**: All $n$ vertices are distinct, the signed area is strictly positive (CCW), non-adjacent edges are disjoint over $\mathbb{Q}^2$, and adjacent edges meet only at their shared vertex.
2. **Exact Visibility Characterization (`polyOf_vis_iff_target`)**: Using exact rational arithmetic (`RatQ`) and exact vertical ray-casting (`RayCrossesEdge` / `rayCount` / `InPoly`), the closed segment $`[P(f)_u, P(f)_v]`$ lies inside $P(f)$ if and only if $(u, v)$ is an edge of `targetAdj m r f`:
   - $T$ forms a clique completely joined to $W$;
   - $W$ induces the simple path $`W_0 - W_1 - \dots - W_{2m-1}`$;
   - Each pocket tip $`B_i`$ sees exactly $`\{W_{2i}, W_{2i+1}\} \cup \{T_0, \dots, T_{v_i - 1}\}`$, giving $`\deg(B_i) = v_i + 2 \in \{3, \dots, m + 1\}`$.
3. **Graph Automorphism Rigidity (`targetAdj_iso_imp_eq_or_rev`)**: The three vertex classes have disjoint degree bands ($\deg(B) \le m + 1 < m + 2 \le \deg(W) \le m + r + 3 < 3m + r - 1 \le \deg(T)$), so any graph isomorphism $\varphi : G(f) \xrightarrow{\sim} G(g)$ preserves $B$, $W$, and $T$ setwise, acts as a path automorphism on $W$ (identity or reversal), and therefore forces $g = f$ or $g = \mathrm{rev}(f)$.
4. **Canonical Code Counting (`two_mul_canonCodes_ge`)**: Filtering all $(m - 1)^m$ codes to those with $`f \le_{\mathrm{lex}} \mathrm{rev}(f)`$ yields a duplicate-free family of $K$ codes with $2K \ge (m - 1)^m$ whose polygons have pairwise non-isomorphic visibility graphs.

---

## 4. Formal Verification & Independent Testing

| File | Lines | Tool / Runtime | Result |
|---|---:|---|---|
| `PolygonVisibilityCount.lean` | 5,258 | Lean `v4.36.0` (`Init`-only, zero external imports), ~48 s | Exit 0, zero warnings |
| `verify_all.py` | 327 | Python 3 stdlib-only (`fractions`, `itertools`, `math`) | Exit 0, all checks passed |

### Axiom Check (`#print axioms`)

```
'PolygonVisibilityCount.main_counting_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'PolygonVisibilityCount.beats_any_exponential' depends on axioms: [propext, Classical.choice, Quot.sound]
'PolygonVisibilityCount.beats_ghosh_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Only the three standard Lean 4 kernel axioms are used. All geometric predicates (orientation, segment containment, vertical ray-casting, simplicity, and visibility) are defined from first principles over exact rationals (`RatQ`) with zero external libraries and zero custom axioms.

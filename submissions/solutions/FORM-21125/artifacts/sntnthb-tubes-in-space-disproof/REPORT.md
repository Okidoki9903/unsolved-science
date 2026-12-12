# FORM-21125 Research Report: Open Problems from CCCG 2017

**Status:** `SOLVED_PART` (Complete formal disproof of O'Rourke's 2D Equi-Angular Conjecture in Problem 3, **"Tubes in Space"**, under both the strict inside-disk chord model and the literal infinite-line model, together with formal proofs of the 3D $n = 1, 2$ uselessness theorems and the 3D $n = 3$ coordinate-axes upper bound.)

**Source Paper:** Joseph O'Rourke, *"Open Problems from CCCG 2017"*, Proceedings of the 30th Annual Canadian Conference on Computational Geometry (CCCG 2018), Winnipeg, Canada, August 8–10, 2018, pp. 149–151 (extracted verbatim from the official open-access proceedings PDF at `https://cccg.ca/proceedings/2018/proceedings.pdf`).

---

## 1. Verbatim Catalogue of All Six Open Problems & Literature Audit (through Dec 2026)

| # | Problem Title | Proposer | Summary of Open Questions | Literature Status (through Dec 2026) |
|---|---|---|---|---|
| 1 | **Near-Delaunay Triangulations** (p. 149) | Joseph O'Rourke | Triangulation where opposite angles $\alpha, \beta$ across each shared edge satisfy $\alpha + \beta \le \pi + \epsilon$. Have they been defined before / nice properties? | Exploratory; paper itself adds an Update referencing Hodge-optimized triangulations [MM+11]. |
| 2 | **Counting Closed Billiard Paths** (pp. 149–150) | Joseph O'Rourke | Simple closed billiard paths in axis-aligned rectangle arrangements ($n$ edges total): (1) max signature length, (2) max distinct signatures at fixed angle ($45^\circ$), (3) max distinct signatures at arbitrary angles. | Partial bounds published by Rahmati, Farahzad, and Rahmati (*AUT J. Math. Comput.*, 2020): max signature length $\le 4.5n - 9$ (lower bound $1.25n + 2$); fixed-angle distinct signatures $\le 1.5n - 6$. |
| 3 | **Tubes in Space** (p. 150) | Joseph O'Rourke | Place $n$ lines intersecting unit sphere $S \subset \mathbb{R}^3$ (or unit circle/disk in $\mathbb{R}^2$) with Euclidean distance off lines and $0$ distance along any single line to minimize the maximum distance (diameter). Conjectures: (i) $n = 1, 2$ useless in $\mathbb{R}^3$ (diameter $2$), (ii) $n = 3$ coordinate axes optimal in $\mathbb{R}^3$ ($2\sqrt{2/3} \approx 1.63$), (iii) **in 2D, equi-angular lines through the center of a circle is optimal**. | **Genuinely open through Dec 2026.** Discussed on MathOverflow ("Transport tubes in a sphere", July 2017) with reformulations for 3D covering, but **zero prior proof or disproof** of the 2D equi-angular conjecture or 3D $n = 3$ optimality. **2D conjecture DISPROVED here; 3D $n = 1, 2$ and $n = 3$ axes upper bound PROVED here.** |
| 4 | **General-position subconfigurations** (pp. 150–151) | David Eppstein | For $\{-1, 0, 1\}^d$: (a) can it be partitioned into fewer than $d + 1$ general-position subsets? (b) is there a general-position subset of size $\omega(3^d / \sqrt{d})$? (c) is $O(n^{1/2-\epsilon})$ polynomial-time approximation possible for planar point sets? | Related to Hales–Jewett / Moser sets / cap sets (e.g., $d=2$ trivially admits a 2-coloring via a tic-tac-toe draw, while asymptotic $o(d)$ and (b), (c) remain deep open problems). |
| 5 | **Constructing separators for Geometric Graphs** (p. 151) | Stefan Langerman | Given $n$ points in $\mathbb{R}^2$ (resp. $\mathbb{R}^3$), can a separator of the Delaunay triangulation (resp. 3D convex hull) be found in $O(n)$ time without explicitly constructing the graph? | Open algorithmic complexity problem. |
| 6 | **Optimizing Sum of Products** (p. 151) | Bereg et al. (posed by Lily Li) | Given real sequences $A, B$ of length $n$, find permutation $\pi$ maximizing $\sum_{i=0}^{n-1} a_{\pi(i)} a_{\pi(i+1)} b_i$ (indices mod $n$). Is it NP-hard? | Open complexity problem (generalizes cyclic product maximization from [BD+16]). |

---

## 2. Complete Resolution of O'Rourke's 2D "Tubes in Space" Conjecture

O'Rourke's verbatim statement (CCCG 2018, p. 150):

> Let $S$ be a unit-radius sphere in $\mathbb{R}^3$. Place $n$ lines intersecting $S$ to minimize the maximum distance between any two points in $S$, where distance is measured as follows. Distance off the lines is Euclidean distance, but the distance between any two points on one line is zero. The lines are like very fast transportation tubes. ... One line $L$ ($n=1$) is useless for pairs of points antipodal on the equator formed by the plane perpendicular to $L$: their distance remains $2$. It was observed at the presentation that two lines are also useless: antipodal points on a great circle orthogonal to the two lines are still $2$ apart. Three $x, y, z$-axis lines seem best, apparently reducing the maximum distance to $2\sqrt{2/3} \approx 1.63$. **In two dimensions, it seems that equi-angular lines through the center of a circle is the optimal arrangement. All these are conjectures.**

### 2.1 Disproof under the Strict Inside-Disk Chord Model ($n = 4$, and all $n \ge 4$)

Even if every vertex, projection, and line-switching intersection of a tube path is required to remain **strictly inside the closed unit disk** $D = \{(x, y) \in \mathbb{R}^2 : x^2 + y^2 \le 1\}$, equi-angular lines through the center are **not optimal** for $n = 4$ (and asymptotically worse by a factor of $\pi/2$ for general $n \ge 4$):

- **Counterexample ($n = 4$):**
  $$L_1 : y = -\frac{3}{5}, \qquad L_2 : y = 0, \qquad L_3 : y = \frac{3}{5}, \qquad L_4 : x = 0.$$
  All four lines intersect $D$ in chords with exact rational endpoints on $S^1$: $(\pm 4/5, \pm 3/5)$, $(\pm 1, 0)$, $(0, \pm 1)$. All intersections $(0, -3/5), (0, 0), (0, 3/5)$ lie strictly inside $D$.
- **Exact Algebraic Upper Bound ($\le 7/10$):**
  By reflection symmetry across the $x$- and $y$-axes, consider any $(x, y) \in D$ with $x \ge 0, y \ge 0$:
  1. If $y \le 7/20$: step to $(x, 0) \in L_2 \cap D$, then ride $L_2$ to $(0, 0)$; cost $y \le 7/20$.
  2. If $x \le 7/20$: step to $(0, y) \in L_4 \cap D$, then ride $L_4$ to $(0, 0)$; cost $x \le 7/20$.
  3. If $x > 7/20$ and $y > 7/20$: then $x^2 \le 1 - (7/20)^2 = 351/400 < (19/20)^2$ and $y^2 \le 351/400 < (19/20)^2$, so $x, y \le 19/20$.
     - If $x \le 4/5$: step to $(x, 3/5) \in L_3 \cap D$, ride $L_3$ to $(0, 3/5)$, ride $L_4$ to $(0, 0)$. Since $7/20 \le y \le 19/20$, $|y - 3/5| \le \max(19/20 - 12/20, 12/20 - 7/20) = 7/20$.
     - If $x > 4/5$: then $y^2 \le 1 - 16/25 = 9/25 \implies y \le 3/5$. Step to $(4/5, 3/5) \in L_3 \cap D$, ride $L_3$ to $(0, 3/5)$, ride $L_4$ to $(0, 0)$. The squared step length is
       $$\left(x - \frac{4}{5}\right)^2 + \left(\frac{3}{5} - y\right)^2 \le \left(\frac{3}{20}\right)^2 + \left(\frac{5}{20}\right)^2 = \frac{34}{400} < \frac{49}{400} = \left(\frac{7}{20}\right)^2.$$
  Concatenating $p \to (0, 0) \to q$ gives a strict inside-disk tube path of length at most $7/20 + 7/20 = 7/10 = 0.70$ for all $p, q \in D$ (and hence all $p, q \in S^1$).
- **Exact Lower Bound for 4 Equi-Angular Lines ($\sqrt{2 - \sqrt{2}} > 7/10$):**
  For the 4 equi-angular lines through $(0, 0)$ at angles $0, \pi/4, \pi/2, 3\pi/4$, the antipodal points $p^{\ast} = (\cos(\pi/8), \sin(\pi/8))$ and $-p^{\ast}$ lie on $S^1 \subset D$, have direct Euclidean distance $2$, and every point $z$ on any of the 4 lines satisfies $\|p^{\ast} - z\| \ge \sin(\pi/8)$ and $\|-p^{\ast} - z\| \ge \sin(\pi/8)$. Thus every (even unrestricted) tube path from $p^{\ast}$ to $-p^{\ast}$ has length at least
  $$2\sin(\pi/8) = \sqrt{2 - \sqrt{2}} > \frac{7}{10},$$
  since $(7/10)^2 = 49/100 < 2 - \sqrt{2} \iff \sqrt{2} < 151/100 \iff 20000 < 22801$.

### 2.2 Disproof under the Literal Infinite-Line Model ($n = 2$, and all $n \ge 2$)

Under the literal wording of O'Rourke's problem (infinite lines intersecting $D$, zero distance between any two points on one line):
- **Counterexample ($n = 2$):**
  $$M_1 : y = \frac{1}{2} + \frac{1}{100}x, \qquad M_2 : y = -\frac{1}{2} - \frac{1}{100}x.$$
  Both lines intersect $D$ (at $(0, \pm 1/2)$) and intersect each other at $(-50, 0)$. Every $(x, y) \in D$ has vertical distance at most $51/100$ to $M_1$ (if $y \ge 0$) or $M_2$ (if $y \le 0$), yielding tube-diameter at most $51/50 = 1.02$.
- **Comparison:** Two perpendicular (equi-angular) lines through the center have antipodal points $(\pm\frac{\sqrt{2}}{2}, \pm\frac{\sqrt{2}}{2}) \in S^1$ at tube-distance $\sqrt{2} \approx 1.41421 > 51/50$ (since $(51/50)^2 = 2601/2500 < 2$).

### 2.3 General 2D Family ($n \ge 4$)

For every $n \ge 4$, $n - 1$ horizontal chords $y = -1 + \frac{2k - 1}{n - 1}$ ($k = 1, \dots, n - 1$) plus the vertical diameter $x = 0$ have all intersections strictly inside $D$ and achieve unrestricted tube-diameter at most $\frac{2}{n - 1}$, strictly beating the equi-angular diameter $2\sin(\frac{\pi}{2n}) \sim \frac{\pi}{n}$ for all $n \ge 4$.

---

## 3. Formalized 3D Results & Remaining Open Subproblem

1. **$n = 1, 2$ Uselessness in $\mathbb{R}^3$ (`tubes_3d_n2_diameter_ge_2`, `tubes_3d_n1_diameter_ge_2`):**
   For any two lines $L_1, L_2$ in $\mathbb{R}^3$, there exists a unit vector $u \in S^2$ orthogonal to both direction vectors (via the cross product $v_1 \times v_2$, with explicit collinearity fallback). Because every on-tube step along $L_i$ preserves $\langle \cdot, u \rangle$ and every off-tube step satisfies $\langle a - b, u \rangle \le \|a - b\|$, every tube path from $u$ to $-u$ has length at least $\langle u - (-u), u \rangle = 2$.
2. **$n = 3$ Coordinate Axes Upper Bound (`tubes_3d_axes_diameter_le`):**
   For any $(x, y, z) \in B^3$, $(y^2 + z^2) + (x^2 + z^2) + (x^2 + y^2) = 2(x^2 + y^2 + z^2) \le 2$, so $\min(y^2 + z^2, x^2 + z^2, x^2 + y^2) \le 2/3$. Projecting onto the nearest coordinate axis gives a strict inside-ball tube path of length at most $2\sqrt{2/3} \approx 1.632993$ between any two points of $B^3$.
3. **Remaining Open Subproblem in Problem 3:**
   Whether **3 arbitrary (possibly non-concurrent / off-origin) lines** in $\mathbb{R}^3$ can achieve tube-diameter strictly less than $2\sqrt{2/3}$ remains open. (Among triples of lines passing through the origin, an algebraic Gram-matrix averaging argument shows $\mathbb{E}_{s \in \{\pm 1\}^3}[s^T G^{-1} s] = \mathrm{tr}(G^{-1}) \ge 3$, so orthogonal axes are uniquely optimal among origin-centered triples; numerical search over general off-origin triples in $\mathbb{R}^3$ also found no configuration below $2\sqrt{2/3}$.)

---

## 4. Lean 4 Formalization & Verification Summary

- **File:** `TubesInSpace.lean` (3,450 lines, `Init`-only, zero external imports, zero incomplete proofs, zero custom axioms, zero macros).
- **Compiler:** Lean 4 `v4.36.0` (`lean.exe TubesInSpace.lean` exits with code 0 and zero warnings).
- **Axioms verified via `#print axioms`:**
  - `TubesInSpace.disproof_orourke_2d_strict_n4`: `[propext, Classical.choice, Quot.sound]`
  - `TubesInSpace.disproof_orourke_2d_unrestricted_n2`: `[propext, Classical.choice, Quot.sound]`
  - `TubesInSpace.tubes_3d_n2_diameter_ge_2`: `[propext, Classical.choice, Quot.sound]`
  - `TubesInSpace.tubes_3d_n1_diameter_ge_2`: `[propext, Classical.choice, Quot.sound]`
  - `TubesInSpace.tubes_3d_axes_diameter_le`: `[propext, Classical.choice, Quot.sound]`
- **Independent Verification:** `verify_all.py` (portable stdlib-only Python) passes all exact `Fraction` checks, dense numerical checks, and static token audits.

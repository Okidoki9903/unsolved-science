# Resolution of Haridis's Open Bound & Structural Problems on Line–Point Arrangements (`FORM-20619`)

**Author:** `albertojrigail`  
**Problem ID:** `FORM-20619`  
**Source:** Alexandros Haridis, *Some Open Problems Regarding the Number of Lines and Slopes in Arrangements that Determine Shapes*, [arXiv:2011.10700v2](https://arxiv.org/abs/2011.10700) (revised Oct 2024; DOI: `10.48550/arxiv.2011.10700`).  
**Formal Verification:** Lean 4.36.0 / Mathlib v4.36.0 (`Form20619.lean`, zero `sorry`, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`).

---

## 1. Scope and Honest Status of Sub-Problems

Haridis (`arXiv:2011.10700v2`, Sections 2 & 4) poses three open problems and one structural characterization concerning finite arrangements $\mathcal{A} = (L, P)$ of construction lines $L$ and registration marks $P$ in the Euclidean plane $\mathbb{R}^2$, defined by:
1. Every point $p \in P$ is a point of intersection of at least two distinct lines in $L$.
2. Any two nonparallel lines in $L$ have a unique point of intersection in $P$.

Let $k = |P|$, $n = |L|$, and $s = |D|$ (where $D$ is the set of distinct slopes/directions of lines in $L$).

| Haridis Problem / Conjecture | Status in this Submission | Formalized Lean Theorem(s) |
|---|---|---|
| **Conjecture 1 (Problem 1 upper bound, §4 p. 11):** $n \le k + 1$ for $k \ge 3$ (sharp) | **PROVED (for all $k \ge 2$, sharp for all $k \ge 2$)** | `haridis_conjecture_1`, `haridis_k_eq_two`, `exists_railtrack`, `exists_augmented_near_pencil` |
| **Problem 1 lower bound (§2 p. 5, §4 p. 11):** *"No comparable conjecture or a concrete result is known for a lower bound"* | **PROVED EXACTLY (sharp for every $k \ge 1$):** $n \ge n_{\min}(k) := \min\{n \in \mathbb{N} : \binom{n}{2} \ge k\}$ | `haridis_problem_1_lower_bound`, `exists_arrangement_min_lines` |
| **Problem 2 (Slope bounds, §2 p. 5, §4 p. 11):** $2 \le s \le k$ for $k \ge 3$ (sharp) | **PROVED (for all $k \ge 2$, both bounds sharp for all $k \ge 3$)** | `haridis_problem_2_slope_bounds`, `exists_railtrack`, `exists_near_pencil_linear_space` |
| **Section 4 Linear-Space Characterization (§4 pp. 10–11):** Linear spaces for $k > 5$ are precisely near-pencils (with one isolated exception at $k = 5$) | **PROVED COMPLETELY (including `↔` for $k > 5$, geometric structure, and existence of the isolated $(5, 6, 4)$ exception):** | `haridis_linear_space_classification`, `haridis_linear_space_gt_five_iff`, `exists_near_pencil_linear_space`, `exists_five_point_linear_space` |
| **Problem 3 (Enumeration, §2 p. 5):** Count combinatorially / projectively distinct arrangements with exactly $k$ points | **OPEN / UNADDRESSED** | — |

All four resolved statements are bundled together in the master theorem `Form20619.form_20619_main`.

---

## 2. Formalization Model (Anti-Loophole Geometry)

Each straight line in $\mathbb{R}^2$ is represented in `Line2D` by its canonical Hesse normal form
$$a x + b y = c, \qquad a^2 + b^2 = 1, \qquad (a > 0 \;\lor\; (a = 0 \land b = 1)).$$
We formally verify the standard Euclidean incidence properties so that `Line2D` is in canonical bijection with straight lines in $\mathbb{R}^2$:
- **Point-set extensionality (`Line2D.ext_pointSet`):** two `Line2D` values have the same point set in $\mathbb{R}^2$ if and only if they are equal.
- **Parallelism (`Line2D.parallel_iff_det_zero`, `Line2D.parallel_iff_eq_or_disjoint`):** `l₁.Parallel l₂` (equality of canonical normals `l₁.slope = l₂.slope`) is equivalent to vanishing determinant $a_1 b_2 - b_1 a_2 = 0$ and equivalent to $l_1 = l_2$ or disjointness in $\mathbb{R}^2$.
- **Unique intersection & unique joining line (`Line2D.existsUnique_inter_of_not_parallel`, `Line2D.existsUnique_line_through`):** nonparallel lines intersect in a unique point; any two distinct points lie on a unique line.
- **Arrangement predicate (`IsArrangement`):** encodes Haridis's conditions (1) and (2) verbatim, and `IsArrangement.points_eq_interPoints` proves $P = \text{interPoints}(L)$.

---

## 3. Proof Overview

### 3.1. Lenchner's Affine Ordinary Point Theorem (`exists_ordinary_point`)
*Attribution:* The existence of an affine ordinary point in a non-parallel, non-concurrent real line arrangement is the sharpened dual of the Sylvester–Gallai theorem due to J. Lenchner (IBM Research Report RC23411, 2004). We give a self-contained, elementary, coordinate-free proof in canonical Hesse normal form.

Given a finite set $L$ of lines in $\mathbb{R}^2$ that are neither all parallel nor all concurrent, let $S = \{(p, \ell) \in P(L) \times L \mid p \notin \ell\} \neq \emptyset$, and choose $(p_0, \ell_0) \in S$ minimizing the perpendicular distance $d(p_0, \ell_0) = d_0 > 0$.

- **Case 1 (no line of $L$ through $p_0$ is parallel to $\ell_0$):** If $p_0$ lies on $\ge 3$ lines $\ell_1, \ell_2, \ell_3 \in L$, all three meet $\ell_0$ at three distinct points $q_1, q_2, q_3 \in P(L)$. By pigeonhole (`exists_same_side_of_three`), two of them lie on the same side of the foot of $p_0$ on $\ell_0$, say $0 \le t_a < t_b$. Our squared perpendicular-drop inequality (`Line2D.kelly_drop`) gives $q_a \notin \ell_b$ and
  $$d(q_a, \ell_b)^2 = \frac{d_0^2 (t_b - t_a)^2}{d_0^2 + t_b^2} < d_0^2,$$
  contradicting the minimality of $d_0$. Hence $p_0$ lies on exactly two lines of $L$.
- **Case 2 (some line $\ell_3 \in L$ through $p_0$ is parallel to $\ell_0$):** Consider the finite nonempty set $B = P(L) \cap (\ell_0 \cup \ell_3)$ and choose $z \in B$ minimizing the signed coordinate along the unit tangent $u = (-b_0, a_0)$ of $\ell_0$. Let $\ell_{\text{own}} \in \{\ell_0, \ell_3\}$ be the line containing $z$ and $\ell_{\text{opp}}$ the opposite parallel line. Then $d(z, \ell_{\text{opp}}) = d_0$. If $z$ lies on $\ge 3$ lines of $L$, two lines $\ell_a, \ell_b \in L \setminus \{\ell_{\text{own}}\}$ through $z$ are nonparallel to $\ell_{\text{opp}}$, hence meet $\ell_{\text{opp}}$ at distinct points $q_a, q_b \in B$. By minimality of $z$ in $B$, both $q_a, q_b$ satisfy $0 \le \langle q_i - z, u \rangle$, so WLOG $0 \le t_a < t_b$. Applying the exact same `Line2D.kelly_drop` gives $0 < d(q_a, \ell_b) < d_0$, contradiction! Hence $z$ lies on exactly two lines of $L$.

### 3.2. Conjecture 1 & Problem 2 (`haridis_conjecture_1`, `haridis_problem_2_slope_bounds`)
- **Conjecture 1 (`|L| ≤ k + 1` for `k ≥ 2`):** Induction on $|L|$ (`card_le_interPoints_add_one`). Delete one line $\ell_1$ through an ordinary point $p \in P(L)$ (which strictly drops $|P|$ by at least $1$, since $p \notin P(L \setminus \{\ell_1\})$). In the remaining set $L' = L \setminus \{\ell_1\}$:
  - If all lines in $L'$ are parallel, $\ell_1$ intersects each of them in $|L'| = |L| - 1$ distinct points of $P(L)$.
  - If all lines in $L'$ are concurrent at $q$, then $q \notin \ell_1$, $q \in P(L)$, and at most one line in $L'$ is parallel to $\ell_1$, giving at least $1 + (|L'| - 1) = |L| - 1$ points in $P(L)$.
  - Otherwise apply the induction hypothesis to $L'$.
- **Problem 2 (`2 ≤ |D| ≤ k` for `k ≥ 2`):**
  - Lower bound $|D| \ge 2$ follows immediately from $k \ge 2 > 0$ (not all lines parallel).
  - Upper bound $|D| \le k$: if $|D| < |L|$, Conjecture 1 gives $|D| \le |L| - 1 \le k$. If $|D| = |L|$ (all lines pairwise nonparallel), the same induction (`card_le_interPoints_of_pairwise_not_parallel`) yields $|L| \le |P(L)| = k$ (since in the concurrent subcase no line of $L'$ is parallel to $\ell_1$, yielding $1 + |L'| = |L|$ points).
- **Tightness (`exists_railtrack`, `exists_near_pencil_linear_space`, `exists_augmented_near_pencil`):**
  - Railtrack ($y = 0$ and $x = 0, 1, \dots, k-1$) achieves $(|P|, |L|, |D|) = (k, k + 1, 2)$ for all $k \ge 2$.
  - Near-pencil ($y = 0$ and $x + j y = j$ for $j = 0, \dots, k-2$) achieves $(|P|, |L|, |D|) = (k, k, k)$ for all $k \ge 3$ and satisfies both `IsNearPencil` and `IsLinearSpace`.
  - Augmented near-pencil (adding $y = 1$ through the apex $(0, 1)$) achieves $(|P|, |L|, |D|) = (k, k + 1, k)$ for all $k \ge 3$ and satisfies neither `IsLinearSpace` nor `IsNearPencil` (confirming Haridis §4 p. 11).

### 3.3. Problem 1 Exact Lower Bound (`haridis_problem_1_lower_bound`, `exists_arrangement_min_lines`)
- **Lower bound:** Mapping each $p \in P$ to an unordered pair of distinct lines of $L$ meeting at $p$ is injective into $\binom{L}{2}$, so $k = |P| \le \binom{|L|}{2}$.
- **Exact sharpness for every $k \ge 1$:** Let $n \ge 2$ be minimal with $k \le \binom{n}{2}$, so $\binom{n-1}{2} < k \le \binom{n}{2}$, and the gap $d = \binom{n}{2} - k$ satisfies $0 \le d \le n - 2$. Write $d = 3q + r$ with $q = \lfloor d / 3 \rfloor$ and $r = d \bmod 3 \in \{0, 1, 2\}$. Then
  $$3q + 2r = d + r \le (n - 2) + 2 = n.$$
  Form a list of $n$ prescribed slope classes consisting of $q$ parallel triples (each eliminating $\binom{3}{2} = 3$ intersections), $r$ parallel pairs (each eliminating $\binom{2}{2} = 1$ intersection), and $s = n - 3q - 2r \ge 0$ singleton slopes. Inductively choosing each line's offset $c \in \mathbb{R}$ outside the finite forbidden set of existing offsets and offsets hitting existing pairwise intersections (`exists_general_lines_with_slopes`) yields an arrangement with zero triple concurrencies, $|L| = n$, and
  $$|P| = \binom{n}{2} - (3q + r) = \binom{n}{2} - d = k.$$

### 3.4. Section 4 Linear-Space Classification (`haridis_linear_space_classification`, `haridis_linear_space_gt_five_iff`, `exists_five_point_linear_space`)
Following Haridis §4 (p. 8), `IsNearPencil L P` requires a base line $\ell_0 \in L$ containing $k - 1$ points (all of $P$ except a unique apex $a \in P$), every other line $\ell \in L \setminus \{\ell_0\}$ to contain $a$ and have exactly $2$ points of $P$, and every point $p \in P \setminus \{a\}$ to be joined to $a$ by a line of $L$. Thus every near-pencil arrangement with $k \ge 3$ is automatically a linear space (`IsNearPencil.isLinearSpace`), while augmented near-pencils are explicitly excluded (`exists_augmented_near_pencil`).

Let $(L, P)$ be a linear-space arrangement with $k = |P| \ge 3$ that is not a near-pencil.
1. **Primal Sylvester–Gallai (`sylvester_gallai_linear_space`):** Minimizing $d(p, \ell)$ over non-incident $(p, \ell) \in P \times L$ and applying `Line2D.kelly_drop` yields an ordinary line $\ell_0 \in L$ with $P \cap \ell_0 = \{a, b\}$.
2. **Parallel pair in $R = P \setminus \{a, b\}$:** Since $(L, P)$ is not a near-pencil, $R$ is contained neither in any line through $a$ nor in any line through $b$; picking three points $c, d, e \in R$ forces at least one pair to determine a line parallel to $\ell_0$.
3. **Harmonic/Trapezoid Rigidity (`trapezoid_must_be_parallelogram`):** Using orthonormal coordinates $(x(p), y(p)) = (\langle p, u_0 \rangle, \text{sdist}(\ell_0, p))$ relative to $\ell_0$, if $c, d \in R$ lie on a line parallel to $\ell_0$ ($y(c) = y(d) = s \neq 0$) and $x(d) - x(c) \neq \pm(x(b) - x(a))$, then both $ac \cap bd = \{f\}$ and $ad \cap bc = \{e\}$ exist in $P$ with $y(e) \neq y(f)$, and the line $ef \in L$ intersects $\ell_0$ at the midpoint $x(m) = \frac{x(a) + x(b)}{2} \notin \{x(a), x(b)\}$, contradicting $P \cap \ell_0 = \{a, b\}$.
4. **Uniqueness & Existence of $(k, n, s) = (5, 6, 4)$:** Thus $a, b, d, c$ is a parallelogram ($ab \parallel cd$, $ac \parallel bd$) with diagonal center $e = ad \cap bc \in P$ ($y(e) = s/2$). Any sixth point $w \in P \setminus \{a, b, c, d, e\}$ cannot have $y(w) = 0$ (since $P \cap \ell_0 = \{a, b\}$) nor $y(w) = s$ (applying trapezoid rigidity to $(c, w)$ and $(d, w)$ forces $x(b) = x(a)$); hence $wc$ and $wd$ both meet $\ell_0$ in distinct points of $\{a, b\}$, forcing either $w \in ac \cap bd = \emptyset$ or $w \in ad \cap bc = \{e\}$, contradiction. Therefore $P = \{a, b, c, d, e\}$ ($k = 5$), $L = \{ab, cd, ac, bd, ad, bc\}$ ($n = 6$), and $|D| = 4$ (`IsParallelogramWithDiagonals L P`). Consequently, for every $k > 5$, `IsLinearSpace L P ↔ IsNearPencil L P` (`haridis_linear_space_gt_five_iff`). Finally, `exists_five_point_linear_space` exhibits the concrete square $[0, 2]^2$ with center $(1, 1)$ and its 4 sides + 2 diagonals, proving the isolated $k = 5$ exception is inhabited and not a near-pencil.

---

## 4. Verification Summary

- Direct compilation: `env -C formal lake env lean Form20619.lean` — **PASS** (exit 0, zero errors, zero warnings).
- Axiom & static audit: `python3 tools/lean_check.py --require-compile Form20619.lean` — **PASS** (standard axioms only: `propext`, `Classical.choice`, `Quot.sound`).
- Schema & catalog validation: `python3 tools/unsolved.py check` and `python3 scripts/verify_submissions.py` — **PASS**.

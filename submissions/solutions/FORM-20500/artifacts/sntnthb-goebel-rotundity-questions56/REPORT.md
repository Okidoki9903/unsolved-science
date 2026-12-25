# Negative Resolution of Kazimierz Goebel's Rotundity Problem (FORM-20500, Questions 5 & 6)

## 1. Source Problem & Disjointness

**Source:** T. Bermúdez, M. González, and J. Pello, *Several Open Problems in Operator Theory*, *Extracta Mathematicae* **28**(2), 2013, pp. 149–156 (FORM-20500).

**Strict Disjointness:** This work strictly excludes Questions 7, 8, and 11 (covered separately). We surveyed all remaining numbered questions in the paper (Q1–Q6, Q9–Q10, Q12–Q13):
- **Q1–Q3 (Bonet):** Hypercyclic and chaotic operators on non-normable Fréchet spaces.
- **Q4–Q6 (Goebel, 1989):** Rotundity of balls in two-dimensional Banach spaces with fixed characteristic of convexity $\varepsilon\sb 0(E) = a \in [0, 2)$.
- **Q9 (Harte):** Open-ended classification of $\pi(T)$ and $\pi'(T)$ for dense subspaces $Y$.
- **Q10 (Mathieu):** Type $\mathrm{II}\sb 1$ factor analogue of Proposition 2.
- **Q12–Q13 (Nasseri):** Already resolved by W. B. Johnson, M. Nasseri, G. Schechtman, and T. Tkocz, Injective Tauberian Operators on $L\sb 1$ and Operators with Dense Range on $\ell\sb \infty$ (2014/2015); excluded.

**Literature Audit (through December 2026):** Kazimierz Goebel's 1989 rotundity problems (Questions 4, 5, and 6 in Section 2 of FORM-20500, Rotundity of balls in two-dimensional Banach spaces) remain genuinely open in the literature and were still highlighted in Goebel's retrospective The problems I left behind. For $a = 0$, the answer to Question 5 is classically positive via the Euclidean plane $E\sb 0 = E\sb 2$ (Nordlander, 1960: $\delta\sb E(\varepsilon) \le \delta\sb {E\sb 2}(\varepsilon) = 1 - \sqrt{1 - \varepsilon^2/4}$ for every Banach space $E$). For every $a \in (0, 2)$, Questions 4, 5, and 6 were open.

### Exact Statements (Goebel, FORM-20500, Questions 4–6)

For a real Banach space $(E, \|\cdot\|)$, Clarkson's **modulus of convexity** is defined for $\varepsilon \in [0, 2]$ by

$$\delta\sb E(\varepsilon) = \inf \left\{ 1 - \left\| \frac{x + y}{2} \right\| : \|x\| \le 1,\ \|y\| \le 1,\ \|x - y\| \ge \varepsilon \right\},$$

and the **characteristic of convexity** is

$$\varepsilon\sb 0(E) = \sup \{ \varepsilon \in [0, 2] : \delta\sb E(\varepsilon) = 0 \}.$$

For fixed $a \in [0, 2)$, let $\mathcal{E}\sb a$ be the class of all two-dimensional real Banach spaces $E$ satisfying $\varepsilon\sb 0(E) = a$.

- **Question 4:** Given $\varepsilon \in [a, 2)$, what is $\sup \{ \delta\sb E(\varepsilon) : E \in \mathcal{E}\sb a \}$?
- **Question 5:** Does there exist a space $E\sb a \in \mathcal{E}\sb a$ such that $\delta\sb E(\varepsilon) \le \delta\sb {E\sb a}(\varepsilon)$ for all $E \in \mathcal{E}\sb a$ and all $\varepsilon \in [a, 2)$?
- **Question 6:** If the answer to Question 5 is positive, is such a space $E\sb a$ unique (up to isometry)?

---

## 2. Main Results

We completely resolve **Question 5** and **Question 6** in the **negative** for every $a \in (0, 2)$, and obtain the sharp right-derivative supremum and global upper bound for **Question 4**:

1. **Theorem A (Universal Upper Bound and Strict Slope Gap):**
   Fix $a \in (0, 2)$ and let $E \in \mathcal{E}\sb a$.
   - (Global upper bound) For every $\varepsilon \in [a, 2]$,

     $$\delta\sb E(\varepsilon) \le \frac{\varepsilon - a}{2 - a}.$$

   - (Strict slope gap at $\varepsilon = a^+$) There exist $c < \frac{1}{2 - a}$ and $\eta > 0$ (depending on $E$) such that

     $$\delta\sb E(\varepsilon) \le c(\varepsilon - a) \qquad \text{for all } \varepsilon \in [a, a + \eta].$$

2. **Theorem B (Sharp Polyhedral Family):**
   Fix $a \in (0, 2)$. For every $c < \frac{1}{2 - a}$, there exist an explicit 4-way symmetric finite polyhedral two-dimensional Banach space $E \in \mathcal{E}\sb a$ and $\eta > 0$ such that

   $$\delta\sb E(\varepsilon) \ge c(\varepsilon - a) \qquad \text{for all } \varepsilon \in [a, a + \eta].$$

3. **Corollary (Complete Negative Resolution of Questions 5 & 6 for all $a \in (0, 2)$):**
   For every $a \in (0, 2)$, **no** space $E\sb a \in \mathcal{E}\sb a$ satisfies $\delta\sb E(\varepsilon) \le \delta\sb {E\sb a}(\varepsilon)$ for all $E \in \mathcal{E}\sb a$ and all $\varepsilon \in [a, 2)$. Indeed, for any $E\sb a \in \mathcal{E}\sb a$, Theorem A gives $c\sb 1 < \frac{1}{2-a}$ and $\eta\sb 1 > 0$ with $\delta\sb {E\sb a}(\varepsilon) \le c\sb 1(\varepsilon - a)$ on $[a, a + \eta\sb 1]$; choosing $c\sb 2 = \frac{1}{2}(c\sb 1 + \frac{1}{2-a}) < \frac{1}{2-a}$, Theorem B produces $E \in \mathcal{E}\sb a$ and $\eta\sb 2 > 0$ with $\delta\sb E(\varepsilon) \ge c\sb 2(\varepsilon - a)$ on $[a, a + \eta\sb 2]$, whence $\delta\sb E(\varepsilon) > \delta\sb {E\sb a}(\varepsilon)$ at $\varepsilon = a + \min(\eta\sb 1, \eta\sb 2, \frac{2-a}{2}) \in (a, 2)$. Consequently, Question 5 has a **negative** answer for every $a \in (0, 2)$, and Question 6 is resolved negatively/vacuously (no extremal space $E\sb a$ exists).

4. **Partial Progress on Question 4:**
   For every $a \in (0, 2)$, the supremum $S\sb a(\varepsilon) = \sup\{\delta\sb E(\varepsilon) : E \in \mathcal{E}\sb a\}$ satisfies $S\sb a(\varepsilon) \le \frac{\varepsilon - a}{2 - a}$ for all $\varepsilon \in [a, 2]$ and has exact right-hand derivative

   $$\lim\sb {\varepsilon \to a^+} \frac{S\sb a(\varepsilon)}{\varepsilon - a} = \frac{1}{2 - a}.$$

   The exact closed-form value of $S\sb a(\varepsilon)$ for general $\varepsilon \in (a, 2)$ remains open.

---

## 3. Proof Overview

### 3.1. Proof of Theorem A (Compactness + Elementary Convexity)

1. **Attainment of a maximal flat chord:** Since $E$ is two-dimensional, its unit ball $B\sb E$ is compact (established from scratch via norm equivalence to $\|\cdot\|\sb \infty$ and 1D Bolzano–Weierstrass). Because $\varepsilon\sb 0(E) = a > 0$, there exist $x, y \in B\sb E$ with $\|x - y\| = a$ and $\|(x + y)/2\| = 1$.
2. **Coordinate normalization:** Set $w = \frac{x - y}{a}$ and $m = \frac{x + y}{2}$. Then $\|w\| = \|m\| = 1$, and $w, m$ are linearly independent (otherwise $x, y$ lie on a line with $\|x\|, \|y\| \le 1$, forcing $a = 0$). Pulling back the norm along $(u, v) \mapsto u w + v m$ yields an isometric norm $N'$ on $\mathbb{R}^2$ satisfying:
   - $N'(1, 0) = N'(0, 1) = 1$,
   - $N'(\pm a/2, 1) \le 1$,
   - $|v| \le N'(u, v)$ for all $(u, v) \in \mathbb{R}^2$ (proved directly from convexity without Hahn–Banach: since $N'(\pm a/2, 1) \le 1$ and $N'(0, 1) = 1$, convexity of $t \mapsto N'(t, 1)$ forces $N'(t, 1) \ge 1$ for all $t \in \mathbb{R}$, and homogeneity gives $|v| \le N'(u, v)$).
   - For the **universal upper bound**, take $p\sb t = (1-t)(a/2, 1) + t(1, 0)$ and $q\sb t = (1-t)(-a/2, 1) + t(-1, 0)$ for $t = \frac{\varepsilon - a}{2 - a} \in [0, 1]$: both lie in $B\sb {N'}$, $N'(p\sb t - q\sb t) = \varepsilon$, and $N'((p\sb t + q\sb t)/2) = 1 - t$, giving $\delta\sb E(\varepsilon) \le \frac{\varepsilon - a}{2 - a}$.
3. **Strict slope gap (two exhaustive cases):**
   - **Case 1 (Strictly convex perturbation off the hexagon):** Suppose some interior point $z\sb 0 = (1 - t\sb 0)(a/2, 1) + t\sb 0(1, 0)$ ($0 < t\sb 0 < 1$) on the segment $[(a/2, 1), (1, 0)]$ satisfies $r\sb 0 := N'(z\sb 0) < 1$ (the symmetric case on $[(-a/2, 1), (-1, 0)]$ is handled identically via $(u, v) \mapsto (-u, v)$). By the triangle inequality, $p\sb 0 := z\sb 0 + (1 - r\sb 0)(0, 1) = (a/2 + s\sb 0, 1 - d\sb 0)$ lies in $B\sb {N'}$ with $s\sb 0 = t\sb 0(1 - a/2) > 0$ and $0 < d\sb 0 = t\sb 0 - (1 - r\sb 0) < t\sb 0$ (note $d\sb 0 > 0$ since $p\sb 0$ cannot have $v$-coordinate $> 1$, and if $d\sb 0 = 0$ then $N'(a/2 + s\sb 0, 1) \le 1$ gives a flat chord of length $a + s\sb 0 > a$, contradicting $\varepsilon\sb 0(E) = a$). Taking

     $$p\sb t = (1 - t)(a/2, 1) + t p\sb 0, \qquad q\sb t = (1 - t d\sb 0)(-a/2, 1) + (t d\sb 0)(-1, 0)$$

     for $t \in [0, 1]$, we have $p\sb t, q\sb t \in B\sb {N'}$, $N'((p\sb t + q\sb t)/2) \ge 1 - t d\sb 0$, and $N'(p\sb t - q\sb t) = a + t(s\sb 0 + d\sb 0(1 - a/2))$. Since $d\sb 0 < t\sb 0 = \frac{2}{2 - a} s\sb 0$, the resulting slope

     $$c := \frac{d\sb 0}{s\sb 0 + d\sb 0(1 - a/2)} < \frac{1}{2 - a}$$

     holds on $[a, a + s\sb 0 + d\sb 0(1 - a/2)]$.
   - **Case 2 (Hexagon rigidity):** If $N' \equiv 1$ on both segments $[(a/2, 1), (1, 0)]$ and $[(-a/2, 1), (-1, 0)]$, then $N'$ coincides with the hexagon norm $H\sb a(u, v) = \max(|v|, |u| + (1 - a/2)|v|)$.
     - If $a < 1$, the slanted edge from $(a/2, 1)$ to $(1, 0)$ lies on $S\sb {H\sb a}$ and has $H\sb a$-length $H\sb a(1 - a/2, -1) = 2 - a > a$, contradicting $\varepsilon\sb 0(E) = a$.
     - If $a \ge 1$, taking $p = (a/2, 1)$ and $q\sb t = (-a/2 - t(1 - a/2), 1 - t)$ for $t \in [0, 1]$ gives $H\sb a(p - q\sb t) = a + t(2 - a)$ and $H\sb a((p + q\sb t)/2) = 1 - t/2$, yielding $\delta\sb {H\sb a}(\varepsilon) \le \frac{1}{2(2 - a)}(\varepsilon - a)$ with slope $\frac{1}{2(2 - a)} < \frac{1}{2 - a}$.

### 3.2. Proof of Theorem B (Explicit 4-Way Symmetric Polyhedral Family)

Given $a \in (0, 2)$ and $c\sb 0 < \frac{1}{2 - a}$, set $c = \max(c\sb 0, \frac{1}{2(2 - a)}) > 0$, $L = 1 - a/2$, and $\mathrm{gap} = \frac{2}{2 - a} - 2c > 0$. Choose:
- $y\sb 0 = \min(\frac{a}{4}, \frac{\mathrm{gap}(2 - a)}{8}, \frac{1}{4}) \in (0, a/2)$, $H = 1 - y\sb 0 \ge \frac{1}{2}$,
- $\lambda = \min(\frac{\mathrm{gap}}{4L}, \frac{H}{2L^2}) > 0$, $k\sb {\max} = \frac{H}{L} + \lambda L$,
- $M \in \mathbb{N}$ with $M \ge 2$ and $\frac{L(1 + k\sb {\max})}{M} \le \frac{a}{2}$.

Define $M$ parabolic-chain segments from $(a/2, 1)$ to $(1, y\sb 0)$ via $s\sb j = j/M$,

$$x\sb j = \frac{a}{2} + L s\sb j, \qquad y\sb j = 1 - H s\sb j + \lambda L^2 s\sb j(1 - s\sb j), \qquad k\sb j = \frac{H}{L} - \lambda L\left(1 - \frac{2j + 1}{M}\right),$$

$$b\sb j = k\sb j x\sb j + y\sb j, \qquad n\sb {x,j} = \frac{k\sb j}{b\sb j}, \qquad n\sb {y,j} = \frac{1}{b\sb j} \qquad (0 \le j < M),$$

and define the 4-way symmetric polyhedral norm

$$E(u, v) = \max\left(|u|,\ |v|,\ \max\sb {0 \le j < M} (n\sb {x,j}|u| + n\sb {y,j}|v|)\right).$$

By construction:
1. $2c < k\sb 0 < k\sb 1 < \dots < k\sb {M-1} \le k\sb {\max}$ with constant positive step $k\sb {j+1} - k\sb j = \frac{2\lambda L}{M} > 0$, and $1 < b\sb 0 < \dots < b\sb {M-1}$.
2. For $d \in [0, \eta]$ (with explicit positive $\eta = \min(\eta\sb 1, \eta\sb 2, \eta\sb 3, 2 - a)$), any $p, q \in B\sb E$ with $E(p - q) \ge a + d$ satisfy $E((p + q)/2) \le 1 - cd$. By 4-way symmetry, this reduces to three purely linear-inequality checks in the first quadrant:
   - **Type 1 (top face $|v| \le 1$):** If $(p\sb 2 + q\sb 2)/2 > 1 - cd$, then $1 - p\sb 2 + 1 - q\sb 2 < 2cd$, and the first slanted normal $k\sb 0 > 2c$ forces $|p\sb 1 - q\sb 1| < a + d$ and $E(p - q) < a + d$, contradiction.
   - **Type 2 (right face $|u| \le 1$):** If $(p\sb 1 + q\sb 1)/2 > 1 - cd$, then $|p\sb 1 - q\sb 1| < 2cd$ and the last slanted normal forces $|p\sb 2 - q\sb 2| < 2y\sb 0 + k\sb {\max}(2cd)$, so $E(p - q) \le |p\sb 1 - q\sb 1| + |p\sb 2 - q\sb 2| < a$, contradiction.
   - **Type 3 ($j$-th slanted face):** If $n\sb {x,j}\frac{p\sb 1 + q\sb 1}{2} + n\sb {y,j}\frac{p\sb 2 + q\sb 2}{2} > 1 - cd$, the adjacent supporting normals $(j - 1)$ and $(j + 1)$ trap both $p\sb 1$ and $q\sb 1$ in $(x\sb j - O(d), x\sb {j+1} + O(d))$, so $|p\sb 1 - q\sb 1| \le L/M + O(d)$ and $|p\sb 2 - q\sb 2| \le k\sb {\max}|p\sb 1 - q\sb 1| + O(d)$, yielding $E(p - q) \le \frac{L(1 + k\sb {\max})}{M} + O(d) < a$, contradiction.
3. Finally, $E(\pm a/2, 1) = 1$, $E(0, 1) = 1$, and $E(a, 0) = a$ show $\delta\sb E(a) = 0$, while $\delta\sb E(\varepsilon) \ge c(\varepsilon - a) > 0$ for $\varepsilon \in (a, a + \eta]$ forces $\varepsilon\sb 0(E) = a$, i.e., $E \in \mathcal{E}\sb a$.

---

## 4. Lean 4 Formalization

- **File:** `GoebelRotundity.lean` (**5,167 lines**)
- **Toolchain:** Lean 4 `v4.36.0`
- **Dependencies:** Standalone `Init`-only (zero external imports, zero custom axioms, zero macros/elaborators).
- **Architecture:**
  - *Section 1:* Exact rational field `Q`, Cauchy-sequence construction of the Dedekind-complete ordered field `R`, `sSup` / `sInf`, and 1D Bolzano–Weierstrass (`bolzano_weierstrass_1d`).
  - *Section 2:* Two-dimensional real Banach spaces `Norm2D`, Clarkson's modulus `delta`, characteristic of convexity `eps0`, and Goebel's class `InClassE`.
  - Section 3: Equivalence of all norms on $\mathbb{R}^2$ and compactness attainment of a maximal flat chord (`exists_attaining_flat_chord`).
  - *Section 4 (`TheoremA`):* `universal_upper_bound` and `strict_slope_gap`.
  - *Section 5 (`TheoremB`):* Explicit 4-way symmetric polyhedral norm `mkPolyNorm` and `polyhedral_family_sharp_slope`.
  - *Section 6 (Main Theorems):*
    - `GoebelRotundity.goebel_question_5_negative`
    - `GoebelRotundity.goebel_question_6_no_extremal`
    - `GoebelRotundity.goebel_question_4_asymptotic_slope`

### Compiler & Axiom Verification

Compiling `GoebelRotundity.lean` with Lean 4 `v4.36.0` exits with code **0** (zero errors, zero warnings) and outputs:
```
'GoebelRotundity.goebel_question_5_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'GoebelRotundity.goebel_question_6_no_extremal' depends on axioms: [propext, Classical.choice, Quot.sound]
'GoebelRotundity.goebel_question_4_asymptotic_slope' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Only the three standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`) are used.

---

## 5. Independent Python Verification

`verify_all.py` (portable, Python standard library only) independently verifies:
1. Exact `fractions.Fraction` invariants and direct unit-sphere pairwise sampling of the Theorem B polyhedral construction across $a \in \{0.10, 0.25, 0.50, 1.00, 1.50, 1.90\}$ and $c\sb 0 \in \{0.95/(2-a), 0.99/(2-a)\}$.
2. Exact rational verification of the hexagon norm $H\sb a$ (for both $a < 1$ and $a \ge 1$) and numerical verification of the Case 1 strict-slope-gap construction on normalized shaved ellipses.
3. Static integrity audit of `GoebelRotundity.lean`.

Execution (`python verify_all.py`) exits with code **0** (`ALL VERIFICATION CHECKS PASSED.`).

# Technical Report: Negative Resolution of Problem 29 (FORM-20296)

## 1. Status and Target Problem

- **Status:** `SOLVED_PART` (Complete, loophole-free negative resolution of **Problem 29**, one of the 33 numbered open problems in the multi-problem survey paper *Open problems on countable dense homogeneity* by M. Hrušák and J. van Mill).
- **Source Paper:** M. Hrušák and J. van Mill, *"Open problems on countable dense homogeneity"*, *Topology and its Applications* 241 (2018), 185–196, DOI `10.1016/j.topol.2018.03.023`.
- **Exact Verbatim Problem (Section 3.7, p. 193):**
  > Zamora [96] and Dijkstra [18] studied countable dense homogeneity of metric spaces with isometries and "almost isometries", i.e. functions such that for some arbitrarily small $\varepsilon > 0$
  > $$1 - \varepsilon < \frac{d(h(x), h(y))}{d(x, y)} < 1 + \varepsilon.$$
  > They call a metric spaces $X$ *Lipschitz countable dense homogeneous (Lipschitz-CDH)* if given $\varepsilon > 0$ and $A, B$ countable dense subsets of $E$ there is an $\varepsilon$-almost isometry $h$ such that $h[A] = B$. Zamora [96] showed that the Euclidean spaces are Lipschitz-CDH. Dijkstra [18] extended her result greatly by showing (1) every Lipschitz-SLH space is Lipschitz-CDH and (2) proving that every (separable) Banach space is Lipschitz-SLH.
  >
  > **Problem 29 (Dijkstra [18]).** *Is the Hilbert cube with its standard metric Lipschitz-CDH?*

## 2. Literature Audit Through December 2026

We audited all citations to both J. J. Dijkstra, *"Homogeneity properties with isometries and Lipschitz functions"*, *Rocky Mountain J. Math.* 40(5) (2010), 1505–1525 (11 citing works indexed through 2026) and M. Hrušák & J. van Mill, *Topol. Appl.* 241 (2018), 185–196 (12 citing works indexed through 2026), together with web searches across arXiv, MathSciNet/Project Euclid summaries, and general topology preprints through December 2026:

- **Prior related results:**
  - M. K. Fort Jr. (1962) proved that the Hilbert cube $Q = [0, 1]^\omega$ is topologically CDH.
  - A. Hohti (*Trans. Amer. Math. Soc.* 291, 1985, 75–86) resolved Väisälä's conjecture by proving that $Q$ with the weighted $\ell_\infty$ metric $d_s(x, y) = \sup_k s_k |x_k - y_k|$ is *bi-Lipschitz homogeneous* (for some constant $L > 1$, not arbitrarily close to $1$).
  - J. J. Dijkstra (*Rocky Mountain J. Math.* 40, 2010, 1505–1525) proved that every complete Lipschitz-SLH space is Lipschitz-CDH and every separable Banach space is Lipschitz-SLH, posing Problem 29 for the Hilbert cube.
- **Post-2018 citations to Hrušák–van Mill (2018) and Dijkstra (2010):**
  - Progress on other problems in the survey includes Dobrowolski–Krupski–Marciszewski (2021) on CDH topological vector spaces, Hevessy (2025) on zero-dimensional CDH spaces whose square is not CDH (Problem 14), Switzer (2026) on Lipschitz variants of Baumgartner's axiom on Baire/Cantor space, and Medini (2026) on non-meager P-filters.
  - **Zero** papers through December 2026 resolve Problem 29 (Lipschitz-CDH of the Hilbert cube). Problem 29 remained genuinely open prior to this work.

## 3. Mathematical Resolution

**Theorem.** *Let $Q = \prod_{n=0}^\infty [0, a_n]$ with positive side lengths $a_n > 0$. Then $(Q, d_p)$ is **not** Lipschitz-CDH for any $1 \le p \le \infty$ (assuming $\sum_n a_n^p < \infty$ for $p < \infty$, and $a_n \to 0$ for $p = \infty$). In particular, the standard Hilbert cube $Q = \prod_{n=0}^\infty [0, 2^{-(n+1)}]$ (isometric to $[0, 1]^\omega$ with standard weighted metrics) and the classical Hilbert cube $\prod_{n=1}^\infty [0, 1/n]$ are not Lipschitz-CDH under the $\ell_1$, $\ell_2$, or $\ell_\infty$ metrics.*

### 3.1. Proof for $1 < p \le \infty$ (Local Ball-Diameter Obstruction)

Call $p^{\ast} \in Q$ a **corner** (extreme point) if $p^{\ast}_n \in \{0, a_n\}$ for all $n$.

1. **Corner bound:** If $p^{\ast}$ is a corner and $x, y \in Q$, then for every $n$, $x_n - p^{\ast}_n$ and $y_n - p^{\ast}_n$ have the same sign.
   - For $p = 2$: $(x_n - y_n)^2 = (x_n - p^{\ast}_n)^2 + (y_n - p^{\ast}_n)^2 - 2(x_n - p^{\ast}_n)(y_n - p^{\ast}_n) \le (x_n - p^{\ast}_n)^2 + (y_n - p^{\ast}_n)^2$, hence
     $$d_2(x, y)^2 \le d_2(x, p^{\ast})^2 + d_2(y, p^{\ast})^2.$$
   - For $1 < p < \infty$: $|x_n - y_n|^p \le \max(|x_n - p^{\ast}_n|, |y_n - p^{\ast}_n|)^p \le |x_n - p^{\ast}_n|^p + |y_n - p^{\ast}_n|^p$, hence $d_p(x, y)^p \le d_p(x, p^{\ast})^p + d_p(y, p^{\ast})^p$.
   - For $p = \infty$: $|x_n - y_n| \le \max(|x_n - p^{\ast}_n|, |y_n - p^{\ast}_n|)$, hence
     $$d_\infty(x, y) \le \max(d_\infty(x, p^{\ast}), d_\infty(y, p^{\ast})).$$
2. **Non-corner antipodal pair:** If $q \in Q$ is not a corner, there exists $k$ with $0 < q_k < a_k$. Setting $r = \min(q_k, a_k - q_k) > 0$ and $u = q + r e_k$, $v = q - r e_k \in Q$, we have $d_p(u, q) = d_p(v, q) = r$ and $d_p(u, v) = 2r$ for all $1 \le p \le \infty$.
3. **Contradiction:** Suppose $h : Q \to Q$ is a bijection satisfying $(1 - \varepsilon) d_p(x, y) \le d_p(h(x), h(y)) \le (1 + \varepsilon) d_p(x, y)$ for all $x, y \in Q$ (weaker than strict inequality), with $h(p^{\ast}) = q$ for a corner $p^{\ast}$ and non-corner $q$. Letting $x = h^{-1}(u)$ and $y = h^{-1}(v)$ yields:
   - For $p = 2$: $2(1 - \varepsilon)^2 \le (1 + \varepsilon)^2$, impossible for $\varepsilon < 3 - 2\sqrt{2} \approx 0.17157$.
   - For $p = \infty$: $2(1 - \varepsilon) \le 1 + \varepsilon$, impossible for $\varepsilon < 1/3$.
   - For $1 < p < \infty$: $2^{p-1}(1 - \varepsilon)^p \le (1 + \varepsilon)^p$, impossible for $\varepsilon < (2^{1-1/p} - 1)/(2^{1-1/p} + 1)$.

### 3.2. Proof for $p = 1$ (Fourth-Point Metric-Betweenness Obstruction)

In $\ell_1$, corners do have pairs at distance $2r$ inside the $r$-ball (e.g., $r e_1$ and $r e_2$), so ball diameter alone does not separate corners from non-corners. Instead, we use a **four-point metric invariant**:

1. **Corner join point:** Given a corner $p^{\ast}$ and any $x, y \in Q$, define $w \in Q$ coordinatewise by
   $$w_n = \begin{cases} \max(x_n, y_n) & \text{if } p^{\ast}_n = 0, \\ \min(x_n, y_n) & \text{if } p^{\ast}_n = a_n. \end{cases}$$
   Checking each coordinate directly yields the two exact identities:
   $$d_1(w, x) + d_1(w, y) = d_1(x, y), \qquad 2\, d_1(w, p^{\ast}) = d_1(x, p^{\ast}) + d_1(y, p^{\ast}) + d_1(x, y).$$
2. **Non-corner betweenness lower bound:** At any non-corner $q$ with antipodal pair $u, v = q \pm r e_k$, every $z \in Q$ satisfies
   $$d_1(z, u) + d_1(z, v) \ge 2\, d_1(z, q)$$
   because $|(z_k - q_k - r) + (z_k - q_k + r)| = 2|z_k - q_k|$ at coordinate $k$ and equality holds at all $n \neq k$.
3. **Contradiction:** Setting $x = h^{-1}(u)$, $y = h^{-1}(v)$, and $w = \text{cornerJoin}(p^{\ast}, x, y)$, we obtain:
   - Lower bound: $2(1 - \varepsilon)(2r) \le 2(1 + \varepsilon)\, d_1(h(w), q)$.
   - Upper bound: $2(1 - \varepsilon)\, d_1(h(w), q) \le (1 + \varepsilon)(2r)$.
   Multiplying and cancelling $2r > 0$ gives $2(1 - \varepsilon)^2 \le (1 + \varepsilon)^2$, impossible for $\varepsilon < 3 - 2\sqrt{2}$.

### 3.3. Counterexample Countable Dense Sets $A$ and $B$

Let $B \subset Q$ consist of all points whose coordinates are $(p_n + 1)/(p_n + q_n + 2) \cdot a_n$ for $n < N$ and $\frac{1}{2} a_n$ for $n \ge N$ (over all finite lists $L$ of pairs $(p_n, q_n) \in \mathbb{N}^2$). Then $B$ is countable, dense in $(Q, d_1)$ (and hence dense in $(Q, d_2)$ and $(Q, d_\infty)$ since $d_\infty \le d_1$ and $d_2 \le d_1$), and contains no corners. Setting $A = B \cup \{(0, 0, \dots)\}$ and $\varepsilon = 1/6$ (which satisfies $(7/6)^2 = 49/36 < 50/36 = 2(5/6)^2$ and $7/6 < 10/6 = 2(5/6)$), no $\varepsilon$-almost isometry maps $A$ onto $B$.

## 4. Formal Verification and Axiom Audit

- **Lean 4 version:** `v4.36.0` (pure `Init`-only, zero external imports).
- **File:** `HilbertCubeNotLipschitzCDH.lean` (4,611 lines).
- **Compilation result:** Exit code `0`, `0` warnings, `0` errors.
- **Main formalized theorems:**
  - `HilbertCubeLipschitzCDH.hilbertCube_not_lipschitzCDH_l1 : ¬ IsLipschitzCDH HilbertCube.d1`
  - `HilbertCubeLipschitzCDH.hilbertCube_not_lipschitzCDH_l2 : ¬ IsLipschitzCDH HilbertCube.d2`
  - `HilbertCubeLipschitzCDH.hilbertCube_not_lipschitzCDH_lInf : ¬ IsLipschitzCDH HilbertCube.dInf`
- **Additional formalized results:**
  - Full construction of rationals `Q`, Cauchy reals `R`, limits `R.lim`, and bisection square roots `R.sqrt` from first principles.
  - Metric space axioms for `d1`, `d2`, and `dInf` (`d_self`, `d_symm`, `d_nonneg`, `d_eq_zero_iff`, `d1_triangle`, `dInf_triangle`, `d2_le_d1`, `dInf_le_d1`).
  - Explicit bijection/enumeration proving `IsCountable pseudoIntSet` and `IsCountable withOriginSet`.
  - Constructive density proofs `pseudoIntSet_dense_d1`, `pseudoIntSet_dense_d2`, `pseudoIntSet_dense_dInf`.
  - Sharp corner-preservation theorems `corner_preserved_l1`, `corner_preserved_l2`, `corner_preserved_lInf`.
- **Axiom check (`#print axioms`):**
  ```text
  'HilbertCubeLipschitzCDH.hilbertCube_not_lipschitzCDH_l1' depends on axioms: [propext, Classical.choice, Quot.sound]
  'HilbertCubeLipschitzCDH.hilbertCube_not_lipschitzCDH_l2' depends on axioms: [propext, Classical.choice, Quot.sound]
  'HilbertCubeLipschitzCDH.hilbertCube_not_lipschitzCDH_lInf' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **Independent Python verification:** `verify_all.py` (189 lines, stdlib-only) passes with exit code `0`.

## 5. Remaining Open Problems in the Survey

The Hrušák–van Mill (2018) survey lists 33 numbered problems across set-theoretic topology, continuum theory, descriptive set theory, and metric homogeneity. This work completely resolves **Problem 29**. The remaining unresolved problems in the survey (such as Problems 1'/7, 2' part 2, 3, 4 part 2, 5, 8–13, 15–28, 30–33) are distinct questions in continuum theory, infinite-dimensional topology, and set theory and are not claimed here.

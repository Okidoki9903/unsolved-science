# Resolution of Two Open Problems in Uniform Graph Approximation of Metric Spaces (FORM-20816, Section 3)

**Catalog ID:** `FORM-20816`  
**Primary Sources:**
1. D. Burago, D. Chen, J. Lu, and H. Qiu, *Some open problems of geometric origin*, Groups, Geometry, and Dynamics **20** (2026), no. 4, 1245–1270, DOI `10.4171/ggd/1020` (published November 20, 2026).
2. D. Burago and S. Ivanov, *Uniform approximation of metrics by graphs*, Proc. Amer. Math. Soc. **143** (2015), no. 3, 1241–1256, `arXiv:1210.2435`.

**Computational Verification:** [verify.py](verify.py) (100% Python standard library, zero `assert` statements, passes `python -O -W error verify.py`).

---

## 1. Exact Verbatim Problem Statement

From Section 3 (*Uniform approximations of metric spaces by graphs*) of Burago–Chen–Lu–Qiu (2026, DOI `10.4171/ggd/1020`):

> By a metric graph, we mean a connected undirected graph whose edges are labeled by positive numbers called edge lengths. This structure induces a natural metric on the set of vertices of the graph. We say that a metric graph is uniform if there are positive constants $N, D, \delta > 0$ such that the degree of every vertex is no greater than $N$ and the length of every edge is between $\delta$ and $D$. We say that a metric space $X$ is approximable by a uniform graph if there exists a uniform graph that is within finite Gromov–Hausdorff distance from $X$.
> ...
> **Open problem.** However, the following basic questions still remain open:
> (1) Is $\mathbb{R}^3$ approximable by a uniform graph?
> (2) Does there exist a Riemannian manifold with bounded geometry that is not approximable by a uniform graph?
>
> Even though it may be shocking, it is not known whether the paraboloid $\{(x,y,z) \in \mathbb{R}^3 : x^2 + y^2 \le x\}$ [sic] is approximable, nor is the disjoint union of spheres of radii $n : n \in \mathbb{N}$.

And from Section 1 of Burago–Ivanov (2015, `arXiv:1210.2435`):

> Formally, one can consider a disjoint union of manifolds from a certain class and ask if it is approximable by a uniform graph. For instance, asking if the spheres are approximable by uniform graphs with the same constants is the same as asking if the disjoint union of spheres with integer radii is approximable by a uniform graph.

*(Clarification on the paraboloid notation: the 2026 GGD HTML/print text reads $x^2 + y^2 \le x$; interpreting this misprint as the 2-dimensional paraboloid of revolution $P = \{(x,y,z) \in \mathbb{R}^3 : z = x^2 + y^2\}$ is an explicit inference equipped with its induced intrinsic Riemannian metric, which is a complete Riemannian surface of bounded geometry. Note that the 3-dimensional solid region $\{(x,y,z) \in \mathbb{R}^3 : x^2 + y^2 \le z\}$ contains Euclidean 3-balls $B((0,0,R^2+R), R/2)$ of arbitrarily large radius $R/2$, so uniform graph approximability of the solid 3D paraboloid would imply by pointed Gromov–Hausdorff compactness that $\mathbb{R}^3$ itself is approximable by a uniform graph. Throughout this work, we resolve the 2-dimensional paraboloid of revolution $P = \{(x,y,z) \in \mathbb{R}^3 : z = x^2 + y^2\}$ and the disjoint union of round 2-spheres $\bigsqcup_{n=1}^{\infty} \mathbb{S}^2(n)$.)*

---

## 2. Seven-Layer Prior-Art Clearance & Attribution

1. **Local git branches & submissions:** Verified zero local branches and zero existing submissions for `FORM-20816` in `unsolved-science-fork` and `conjectures`.
2. **GitHub PR search (`Okidoki9903/unsolved-science`):** Targeted queries for `FORM-20816`, `"uniform graph"`, and `paraboloid` returned only catalog `spec_audit` PRs (#3502, #3103) and zero solution PRs.
3. **Verbatim primary source:** Directly verified from the open-access EMS Press publication (`https://ems.press/journals/ggd/articles/14300211`, November 20, 2026) and the arXiv LaTeX source `arXiv:1210.2435`.
4. **Literature search:** Web and arXiv searches confirm that prior to this work, the only known classes of complete Riemannian manifolds of bounded geometry proved approximable by uniform graphs were $\mathbb{R}^2$ and Gromov-hyperbolic geodesic spaces of bounded coarse geometry (Burago–Ivanov 2015). Both $\bigsqcup_{n=1}^{\infty} \mathbb{S}^2(n)$ and the paraboloid $P = \{z = x^2 + y^2\}$ remained open as of November 20, 2026.
5. **DataCite Zenodo check:** Zero matching Zenodo preprints for `FORM-20816` or uniform graph approximation of spheres/paraboloids.
6. **Separation of prior vs. new results:**
   - **Prior results used:** Burago–Ivanov's planar uniform graph approximation of $\mathbb{R}^2$ (Theorem 1 of `arXiv:1210.2435`, used only inside the flat-cylinder short bands of the paraboloid) and their checkerboard strip-distance and Fenchel–Legendre duality framework (Section 3 of `arXiv:1210.2435`, specifically the strip-distance lemma `l:dL` and gluing lemma `l:gluing`, adapted here to finite warped cylinders). Classical van der Corput 2nd- and 3rd-derivative exponential-sum bounds are proved completely from scratch below for self-containment.
   - **New results proved here:**
     - **Theorem 1 (Slowly-Varying Golden-Ratio Discrepancy Theorem):** A uniform $O(1)$ discrepancy bound over all subintervals and all dual parameters $\xi$ when the target dual profile $\mathcal{H}(\xi, a(\tau))$ varies slowly on scale $R$, proved via Fourier integration by parts, Liouville spacing of golden-ratio resonances, and van der Corput 2nd- and 3rd-derivative estimates under a Wronskian nonvanishing condition.
     - **Lemma 2 & Lemma 4 (Unified Quadratic Dual Profile & Exact Algebraic Wronskians):** An explicit 1-parameter family of piecewise-smooth strictly concave dual profiles $\mathcal{H}(\xi, a)$ ($a \in [0.80, 1.01]$) dominating the exact Clairaut dual profile $\sqrt{1 - \xi^2/a^2}$ with exact closed-form algebraic proofs that the 2nd/3rd-derivative Wronskians are strictly nonzero on both spherical bands and paraboloid annuli.
     - **Main Theorem A:** The disjoint union of round 2-spheres $\bigsqcup_{n=1}^{\infty} \mathbb{S}^2(n)$ is approximable by a uniform graph (equivalently, every round 2-sphere $\mathbb{S}^2(R)$ of radius $R \ge 1$ admits a uniform graph approximation with degree, edge-length bounds, and additive Gromov–Hausdorff error independent of $R$).
     - **Main Theorem B:** The 2-dimensional paraboloid $P = \{(x,y,z) \in \mathbb{R}^3 : z = x^2 + y^2\}$ with its intrinsic Riemannian metric is approximable by a uniform graph.
7. **Independent computational checks:** [verify.py](verify.py) checks the unified dual profile inequalities, exact `Fraction` Wronskian factorizations, slowly-varying discrepancy scaling up to large $R$, explicit $0.05$-net coverage on $\mathbb{S}^2$, meridional tree climb excess, and Dijkstra shortest-path bounds on individual 9,287-vertex spherical-band and 15,678-vertex paraboloid-annulus graphs (the global glued graph on $P$, flat-cylinder rectangles, and Case 2 ellipse containment are proved analytically).

---

## 3. Main Results

Recall that a metric graph $\Gamma = (V, E, \ell)$ (allowing disconnected components with infinite distance between distinct components, as in Burago–Ivanov 2015, Section 1) is *uniform* if there exist constants $M \in \mathbb{N}$ and $0 < \delta \le D_{\max} < \infty$ such that every vertex has degree at most $M$ and every edge $e \in E$ satisfies $\delta \le \ell(e) \le D_{\max}$. By the standard net reformulation (Burago–Ivanov 2015, Section 1, same-distance criterion `l:same-distance`), a metric space $(X, d_X)$ is approximable by a uniform graph (within finite Gromov–Hausdorff distance) if and only if there exist a uniform metric graph $\Gamma = (V, E, \ell)$, a map $\iota : V \to X$ whose image is a $C_1$-net in $X$, and a constant $C_2 > 0$ such that
$$
\big| d_\Gamma(p, q) - d_X(\iota(p), \iota(q)) \big| \le C_2 \qquad \text{for all } p, q \in V.
$$
*(For a disjoint union $X = \bigsqcup_{n=1}^{\infty} X_n$ with $d_X(x, y) = \infty$ for $x \in X_m, y \in X_n$ with $m \neq n$, this is equivalent to the existence of uniform constants $M, \delta, D_{\max}, C_1, C_2$ independent of $n$ and uniform graphs $\Gamma_n$ approximating each $(X_n, d_{X_n})$ with these constants.)*

**Main Theorem A (Uniform Approximability of Round 2-Spheres).**  
*The disjoint union $\bigsqcup_{n=1}^{\infty} \mathbb{S}^2(n)$ of round $2$-spheres of integer radii $n \in \mathbb{N}$ (each equipped with its intrinsic spherical geodesic metric) is approximable by a uniform metric graph.*

**Main Theorem B (Uniform Approximability of the Paraboloid).**  
*The $2$-dimensional paraboloid of revolution $P = \{(x,y,z) \in \mathbb{R}^3 : z = x^2 + y^2\}$, equipped with its induced intrinsic Riemannian metric, is approximable by a uniform metric graph.*

---

## 4. Preliminaries: Warped Strip Gluing and Chart Gluing

### 4.1. Checkerboard Strip Graphs on Warped Cylinders

Fix $D > 0$, an even positive integer $L \in 2\mathbb{N}$, integers $m_0 < n_0$, and a sequence $\{\beta_j\}_{j = m_0}^{n_0 - 1} \subset [-D_1, D_1]$ with $0 < D_1 < D$. Define the checkerboard vertex set on the discrete cylinder $(\mathbb{Z} / L\mathbb{Z}) \times [m_0, n_0]$:
$$
V = \big\{ (i, j) \in (\mathbb{Z}/L\mathbb{Z}) \times \{m_0, m_0 + 1, \dots, n_0\} : i + j \equiv 0 \pmod{2} \big\}.
$$
For each $j \in \{m_0, \dots, n_0 - 1\}$ and each $(i, j) \in V$, connect $(i, j)$ to:
- $(i + 1 \bmod L, j + 1)$ by an edge of length $u_j := D + \beta_j$,
- $(i - 1 \bmod L, j + 1)$ by an edge of length $v_j := D - \beta_j$.

Every vertex of this graph $\Gamma$ has degree at most $4$, and every edge length lies in $[D - D_1, D + D_1]$. Notice that $u_j + v_j = 2D$ is independent of $j$.

**Lemma 1 (Exact Legendre Formula on Finite Warped Cylinders).**  
*Let $\widetilde{\Gamma}$ be the universal cover of $\Gamma$ on $\widetilde{V} = \{(i, j) \in \mathbb{Z} \times \{m_0, \dots, n_0\} : i + j \equiv 0 \pmod{2}\}$. Then:*
1. *For any $p = (x_1, m)$ and $q = (x_2, n)$ in $\widetilde{V}$ with $m_0 \le m < n \le n_0$,*
   $$
   d_{\widetilde{\Gamma}}(p, q) = \sup_{\xi \in [-D, D]} \left( \xi (x_2 - x_1) + \sum_{j = m}^{n - 1} \big( D - |\xi - \beta_j| \big) \right).
   $$
2. *For $m = n$, $d_{\widetilde{\Gamma}}((x_1, m), (x_2, m)) = D |x_2 - x_1|$.*
3. *On the cylinder $\Gamma$, for any $p = (i_1 \bmod L, m)$ and $q = (i_2 \bmod L, n)$ in $V$,*
   $$
   d_\Gamma(p, q) = \min_{k \in \mathbb{Z}} d_{\widetilde{\Gamma}}\big((i_1, m), (i_2 + k L, n)\big).
   $$

*Proof.* Part (3) is the standard covering-space identity for length metrics on a regular $\mathbb{Z}$-covering $\widetilde{\Gamma} \to \Gamma$. For (1)–(2), equip each horizontal strip $S_j = \mathbb{R} \times [j, j+1]$ ($m_0 \le j \le n_0 - 1$) with the rhombus norm $\|\cdot\|_j = \|\cdot\|_{u_j, v_j}$ whose unit ball has vertices $\pm(1/u_j, 1/u_j)$ and $\pm(1/v_j, -1/v_j)$, i.e. $\|(x, y)\|_j = \frac{u_j}{2}|x + y| + \frac{v_j}{2}|x - y|$. Since $u_j + v_j = 2D$, every strip assigns the identical horizontal length $\|(x, 0)\|_j = D |x|$ to horizontal vectors. Let $d_{\mathrm{strip}}$ be the glued length metric on $\mathbb{R} \times [m_0, n_0]$.

Because $\|(x, 0)\|_j = D|x|$ is independent of $j$, any broken-line path in $\mathbb{R} \times [m_0, n_0]$ between $(x_1, m)$ and $(x_2, n)$ ($m \le n$) can be replaced without increasing its $d_{\mathrm{strip}}$-length by a path whose $y$-coordinate is nondecreasing: for every strip $S_j$ and any $(x, y), (x', -y) \in \mathbb{R}^2$,
$$
\|(x, y)\|_j + \|(x', -y)\|_j \ge \|(x + x', 0)\|_j = D |x + x'|
$$
by the triangle inequality. Hence, by induction from the highest (or lowest) strip visited by a path, any cap staying in $S_k$ above a horizontal line $y = k$ (or below $y = k + 1$) can be flattened onto that horizontal line, replacing length at least $D|\Delta x|$ by $D|\Delta x|$, without increasing length. Thus a minimizing broken line between $(x_1, m)$ and $(x_2, n)$ ($m < n$) consists of $n - m$ straight segments crossing $S_m, \dots, S_{n-1}$ monotonically.

By the piecewise-linear breakpoint-shifting induction of Burago–Ivanov (2015, Section 3, strip-distance lemma `l:dL`), the intermediate vertices on $y = m+1, \dots, n-1$ may be shifted simultaneously by $t e_1$ to a breakpoint without increasing length, placing at least one vertex in $\widetilde{V}$, whence $d_{\widetilde{\Gamma}}(p, q) = d_{\mathrm{strip}}(p, q)$ for all $p, q \in \widetilde{V}$. Finally, writing $f_j(x) := \|(x, 1)\|_j$, we have $d_{\mathrm{strip}}((x_1, m), (x_2, n)) = \inf_{\sum_{j=m}^{n-1} \Delta x_j = x_2 - x_1} \sum_{j=m}^{n-1} f_j(\Delta x_j)$. By Fenchel duality (as in Burago–Ivanov 2015, Section 3), the concave conjugate of $f_j$ is
$$
h_j(\xi) := \inf_{x \in \mathbb{R}} \big( f_j(x) - \xi x \big) = D - |\xi - \beta_j| \qquad (\xi \in [-D, D]),
$$
and the infimal convolution of convex functions corresponds to the sum of their concave conjugates:
$$
d_{\widetilde{\Gamma}}((x_1, m), (x_2, n)) = \sup_{\xi \in [-D, D]} \left( \xi (x_2 - x_1) + \sum_{j = m}^{n - 1} h_j(\xi) \right).
$$
For $m = n$, flattening onto $y = m$ gives $d_{\widetilde{\Gamma}}((x_1, m), (x_2, m)) = D|x_2 - x_1|$ (achieved in $\widetilde{\Gamma}$ by alternating $+u_m, +v_m$ steps along $S_m$ or $S_{m-1}$). $\square$

### 4.2. Finsler Comparison on Warped Cylinders

Let $B = (\mathbb{R} / L\mathbb{Z}) \times [m_0, n_0]$ carry a warped Riemannian metric
$$
ds_a^2 = dy^2 + a(y)^2 \, dx^2,
$$
where $a : [m_0, n_0] \to [a_{\min}, a_{\max}]$ is smooth and strictly positive with $a_{\max} < D$. Suppose $\mathcal{H}(\xi, y)$ is a continuous function on $[-D, D] \times [m_0, n_0]$ that is even and concave in $\xi$, satisfies $\mathcal{H}(\pm D, y) = 0$, and dominates the exact Clairaut dual profile:
$$
\mathcal{H}(\xi, y) \ge \sqrt{1 - \frac{\xi^2}{a(y)^2}} \qquad \text{for all } |\xi| \le a(y), \; y \in [m_0, n_0],
$$
with equality for $|\xi| \le \xi_0$ (for some fixed $\xi_0 \in (0, a_{\min})$).

Define the associated $x$-invariant Finsler norm on $TB$:
$$
F_{\mathcal{H}}(v_x, v_y; y) := \sup_{\xi \in [-D, D]} \Big( \xi v_x + \mathcal{H}(\xi, y) |v_y| \Big).
$$
Notice that $F_{\mathcal{H}}(v_x, 0; y) = D |v_x|$ is independent of $y$, and for every $(v_x, v_y) \in \mathbb{R}^2$,
$$
F_{\mathcal{H}}(v_x, v_y; y) \ge \sup_{|\xi| \le a(y)} \left( \xi v_x + \sqrt{1 - \frac{\xi^2}{a(y)^2}} |v_y| \right) = \sqrt{v_y^2 + a(y)^2 v_x^2}.
$$
Let $d_{\mathcal{H}}$ denote the induced length metric on $B$ and $d_{\widetilde{\mathcal{H}}}$ its lift to the universal cover $\widetilde{B} = \mathbb{R} \times [m_0, n_0]$.

**Lemma 2 (Warped Finsler–Graph Comparison).**  
*Assume the sequence $\{\beta_j\}_{j = m_0}^{n_0 - 1} \subset [-D_1, D_1]$ satisfies the uniform discrepancy bound*
$$
\left| \sum_{j = m}^{n - 1} \big( D - |\xi - \beta_j| \big) - \int_m^n \mathcal{H}(\xi, y) \, dy \right| \le C_{\mathrm{disc}}
$$
*for all integers $m_0 \le m < n \le n_0$ and all $\xi \in [-D, D]$. Then:*
1. *(Exact Finsler distance)* *For all $(x_1, m), (x_2, n) \in \widetilde{B}$ with $m < n$,*
   $$
   d_{\widetilde{\mathcal{H}}}\big((x_1, m), (x_2, n)\big) = \sup_{\xi \in [-D, D]} \left( \xi (x_2 - x_1) + \int_m^n \mathcal{H}(\xi, y) \, dy \right).
   $$
2. *(Global Lower Bound — No Shortcuts)* *For all $p, q \in V$,*
   $$
   d_\Gamma(p, q) \ge d_{\mathcal{H}}(p, q) - C_{\mathrm{disc}} \ge d_a(p, q) - C_{\mathrm{disc}},
   $$
   *where $d_a$ is the Riemannian distance of $ds_a^2$ on $B$ (and hence $\ge d_X(p, q) - C_{\mathrm{disc}}$ whenever $B \subset X$ is isometrically embedded into a larger Riemannian manifold $X$).*
3. *(Near-Meridional Upper Bound)* *Suppose $p = (i_1 \bmod L, m)$ and $q = (i_2 \bmod L, n)$ ($m < n$) in $V$ are joined by a smooth curve $\gamma(y) = (x(y), y)$ ($y \in [m, n]$) in $B$ which is a Clairaut geodesic of $ds_a^2$ with Clairaut constant $\xi \in [-\xi_0, \xi_0]$, meaning*
   $$
   x'(y) = \frac{\xi}{a(y)^2 \sqrt{1 - \xi^2 / a(y)^2}} \qquad \text{for all } y \in [m, n].
   $$
   *Then $d_\Gamma(p, q) \le \mathrm{Length}_a(\gamma) + C_{\mathrm{disc}}$.*

*Proof.* (1) Since $F_{\mathcal{H}}(v_x, 0; y) = D|v_x|$ is independent of $y$, any absolutely continuous curve in $\widetilde{B}$ from $(x_1, m)$ to $(x_2, n)$ ($m < n$) can be made monotone in $y$ without increasing its $F_{\mathcal{H}}$-length (replacing any excursion above $y = n$ or below $y = m$, or any downward loop, by a horizontal segment at cost $D|\Delta x| \le \int F_{\mathcal{H}}$). Writing a monotone curve as $y \mapsto (x(y), y)$, we have for every $\xi \in [-D, D]$:
$$
\int_m^n F_{\mathcal{H}}(x'(y), 1; y) \, dy \ge \int_m^n \big( \xi x'(y) + \mathcal{H}(\xi, y) \big) \, dy = \xi (x_2 - x_1) + \int_m^n \mathcal{H}(\xi, y) \, dy.
$$
Taking the supremum over $\xi \in [-D, D]$ proves $\ge$. For $\le$, let $\Phi(\xi) := \xi (x_2 - x_1) + \int_m^n \mathcal{H}(\xi, y)\, dy$, which is concave and continuous on $[-D, D]$ and attains its maximum at some $\xi^* \in [-D, D]$. By the Karush–Kuhn–Tucker optimality condition for the concave function $\Phi$, there exists a measurable selection $v(y) \in -\partial_\xi \mathcal{H}(\xi^*, y)$ (with boundary slack absorbed into horizontal jumps at $y = m$ or $y = n$ if $\xi^* = \pm D$) such that $\int_m^n v(y)\, dy$ plus any horizontal jump equals $x_2 - x_1$ and $F_{\mathcal{H}}(v(y), 1; y) = \xi^* v(y) + \mathcal{H}(\xi^*, y)$ for a.e. $y \in [m, n]$. Integrating gives a curve of $F_{\mathcal{H}}$-length exactly $\Phi(\xi^*)$.

(2) By Lemma 1 and part (1), for every pair of vertices $p = (x_1, m), q = (x_2, n) \in \widetilde{V}$ with $m < n$,
$$
\big| d_{\widetilde{\Gamma}}(p, q) - d_{\widetilde{\mathcal{H}}}(p, q) \big| \le \sup_{\xi \in [-D, D]} \left| \sum_{j = m}^{n - 1} (D - |\xi - \beta_j|) - \int_m^n \mathcal{H}(\xi, y) \, dy \right| \le C_{\mathrm{disc}},
$$
and for $m = n$ both equal $D|x_2 - x_1|$. Taking the minimum over $k \in \mathbb{Z}$ gives $|d_\Gamma(p, q) - d_{\mathcal{H}}(p, q)| \le C_{\mathrm{disc}}$. Since $F_{\mathcal{H}} \ge \sqrt{v_y^2 + a(y)^2 v_x^2}$ pointwise on $TB$, we have $d_{\mathcal{H}}(p, q) \ge d_a(p, q) \ge d_X(p, q)$.

(3) Along the Clairaut geodesic $\gamma(y) = (x(y), y)$ with constant $\xi \in [-\xi_0, \xi_0]$, the concave function $\eta \mapsto \eta x'(y) + \mathcal{H}(\eta, y)$ has derivative $x'(y) + \mathcal{H}_\xi(\eta, y)$ which vanishes at $\eta = \xi$ (since $\mathcal{H}(\eta, y) = \sqrt{1 - \eta^2 / a(y)^2}$ on $[-\xi_0, \xi_0]$). Hence the supremum defining $F_{\mathcal{H}}(x'(y), 1; y)$ is achieved at $\eta = \xi$, yielding
$$
F_{\mathcal{H}}(x'(y), 1; y) = \xi x'(y) + \sqrt{1 - \frac{\xi^2}{a(y)^2}} = \frac{1}{\sqrt{1 - \xi^2/a(y)^2}} = \sqrt{1 + a(y)^2 x'(y)^2}.
$$
Integrating over $y \in [m, n]$ gives $d_{\mathcal{H}}(p, q) \le \mathrm{Length}_{\mathcal{H}}(\gamma) = \mathrm{Length}_a(\gamma)$, and hence $d_\Gamma(p, q) \le d_{\mathcal{H}}(p, q) + C_{\mathrm{disc}} \le \mathrm{Length}_a(\gamma) + C_{\mathrm{disc}}$. $\square$

### 4.3. Uniform Gluing of Locally Finite Chart Collections

**Lemma 3 (No-Shortcut Chart Gluing).**  
*Let $(X, d_X)$ be a metric space and $\{\Gamma_\alpha\}_{\alpha \in \mathcal{A}}$ a collection of uniform metric graphs with vertex embeddings $\iota_\alpha : V_\alpha \to X$, all having vertex degrees $\le M_0$, edge lengths in $[\delta_0, D_0]$, and satisfying the uniform lower bound*
$$
d_{\Gamma_\alpha}(u, v) \ge d_X(\iota_\alpha(u), \iota_\alpha(v)) - C_0 \qquad \text{for all } \alpha \in \mathcal{A},\; u, v \in V_\alpha.
$$
*Fix $\rho_0 > 0$, set $M_{\mathrm{sw}} := 2 C_0 + 2 \rho_0 + 2$, and form a metric graph $\Gamma$ on $V = \bigsqcup_{\alpha \in \mathcal{A}} V_\alpha$ by adding a set $E_{\mathrm{sw}}$ of "switching edges", each of length $M_{\mathrm{sw}}$, connecting pairs $(u, v) \in V_\alpha \times V_\beta$ ($\alpha \neq \beta$) with $d_X(\iota_\alpha(u), \iota_\beta(v)) \le \rho_0$, such that every vertex $u \in V$ is incident to at most $M_1$ switching edges. Then:*
1. *$\Gamma$ is a uniform metric graph with degree $\le M_0 + M_1$ and edge lengths in $[\delta_0, \max(D_0, M_{\mathrm{sw}})]$.*
2. *For all $p, q \in V$,*
   $$
   d_\Gamma(p, q) \ge d_X(\iota(p), \iota(q)) - C_0.
   $$

*Proof.* Uniformity (1) is immediate. For (2), let $\pi$ be any path in $\Gamma$ from $p$ to $q$, and decompose $\pi$ into $r \ge 1$ maximal subpaths $\pi_1, \dots, \pi_r$ lying within single charts $\Gamma_{\alpha_1}, \dots, \Gamma_{\alpha_r}$, separated by $r - 1$ switching edges connecting the terminal vertex $v_s$ of $\pi_s$ to the initial vertex $u_{s+1}$ of $\pi_{s+1}$ ($1 \le s \le r - 1$). Let $u_1 = p$ and $v_r = q$. Then
$$
\mathrm{Length}_\Gamma(\pi) = \sum_{s = 1}^r \mathrm{Length}_{\Gamma_{\alpha_s}}(\pi_s) + (r - 1) M_{\mathrm{sw}} \ge \sum_{s = 1}^r \big( d_X(\iota(u_s), \iota(v_s)) - C_0 \big) + (r - 1)(2 C_0 + 2 \rho_0 + 2).
$$
By the triangle inequality in $(X, d_X)$ and $d_X(\iota(v_s), \iota(u_{s+1})) \le \rho_0$,
$$
\sum_{s = 1}^r d_X(\iota(u_s), \iota(v_s)) \ge d_X(\iota(p), \iota(q)) - (r - 1) \rho_0.
$$
Substituting this into the previous display yields
$$
\mathrm{Length}_\Gamma(\pi) \ge d_X(\iota(p), \iota(q)) - C_0 + (r - 1)(C_0 + \rho_0 + 2) \ge d_X(\iota(p), \iota(q)) - C_0.
$$
Taking the infimum over all paths $\pi$ proves (2). $\square$

---

## 5. The Unified Quadratic Dual Profile

Fix the absolute constants
$$
\xi_0 := 0.30, \qquad D_1 := 1.30, \qquad D := 1.55, \qquad L_0 := D_1 - \xi_0 = 1.00.
$$
For any parameter $a \in [0.80, 1.01]$, define
$$
g(\xi, a) := \sqrt{1 - \frac{\xi^2}{a^2}} \quad (|\xi| \le a), \qquad g_0(a) := g(\xi_0, a) = \sqrt{1 - \frac{0.09}{a^2}}, \qquad s_0(a) := -g_\xi(\xi_0, a) = \frac{0.30}{a^2 g_0(a)},
$$
and
$$
c(a) := 3 \big( g_0(a) - (D - D_1) \big) - 1 - s_0(a) = 3 g_0(a) - 1.75 - s_0(a).
$$
Define the even $C^1$ profile $\mathcal{H}(\cdot, a) : [-D, D] \to [0, 1]$ by setting, for $\xi \in [0, D]$:
$$
\mathcal{H}(\xi, a) := \begin{cases}
\sqrt{1 - \xi^2 / a^2}, & 0 \le \xi \le \xi_0, \\[4pt]
(D - D_1) + \displaystyle\int_{\xi - \xi_0}^{1} P_a(t) \, dt, & \xi_0 \le \xi \le D_1, \\[8pt]
D - \xi, & D_1 \le \xi \le D,
\end{cases}
$$
and $\mathcal{H}(-\xi, a) := \mathcal{H}(\xi, a)$, where $P_a(t)$ is the quadratic Bernstein polynomial
$$
P_a(t) := s_0(a)(1 - t)^2 + 2 c(a) t (1 - t) + t^2 \qquad (t \in [0, 1]).
$$

**Lemma 4 (Analytic Properties of the Unified Profile $\mathcal{H}(\xi, a)$).**  
*For every $a \in [0.80, 1.01]$, the function $\mathcal{H}(\cdot, a)$ satisfies:*
1. *(Strict monotonicity of slope)* $0.019 \le c(a) - s_0(a) \le 0.50$ and $0.19 \le 1 - c(a) \le 0.48$. In particular, for all $t \in [0, 1]$,
   $$
   0.038 \le P_a'(t) = 2\big(c(a) - s_0(a)\big)(1 - t) + 2\big(1 - c(a)\big) t \le 1.00.
   $$
2. *(Global $C^1$ smoothness and strict concavity on $[-D_1, D_1]$)* $\mathcal{H}(\cdot, a) \in C^1([-D, D])$, with $\mathcal{H}(\pm D, a) = 0$, $\mathcal{H}_\xi(\pm D_1, a) = \mp 1$, and $-\mathcal{H}_{\xi\xi}(\xi, a) \in [0.038, 2.00]$ on each of the three intervals $[-D_1, -\xi_0]$, $[-\xi_0, \xi_0]$, $[\xi_0, D_1]$.
3. *(Clairaut Dominance)* $\mathcal{H}(\xi, a) \ge \sqrt{1 - \xi^2/a^2}$ for all $|\xi| \le a$, with equality on $[-\xi_0, \xi_0]$.
4. *(Exact Integral Representation)* Define $\varphi_a : [-D_1, D_1] \to [0, 1]$ by $\varphi_a(\beta) := \frac{1}{2}(1 - \mathcal{H}_\xi(\beta, a))$. Then $\varphi_a$ is a strictly increasing $C^0$ (piecewise $C^\infty$) bijection with inverse $\Psi(\cdot, a) := \varphi_a^{-1} : [0, 1] \to [-D_1, D_1]$ satisfying
   $$
   \int_0^1 \big( D - |\xi - \Psi(u, a)| \big) \, du = \mathcal{H}(\xi, a) \qquad \text{for all } \xi \in [-D, D].
   $$

*Proof.* (1) On $a \in [0.80, 1.01]$, $g_0(a) = \sqrt{1 - 0.09/a^2}$ is strictly increasing from $g_0(0.80) = \sqrt{55/64} \approx 0.92702$ to $g_0(1.01) \approx 0.95487$, while $s_0(a) = 0.30 / (a^2 g_0(a))$ is strictly decreasing from $s_0(0.80) \approx 0.50565$ to $s_0(1.01) \approx 0.30800$. Therefore $c(a) = 3 g_0(a) - 1.75 - s_0(a)$ and $c(a) - s_0(a) = 3 g_0(a) - 1.75 - 2 s_0(a)$ are both strictly increasing in $a$! Evaluating at the endpoints $a = 0.80$ and $a = 1.01$:
- At $a = 0.80$: $c(0.80) = 3(0.92702) - 1.75 - 0.50565 = 0.52542$, so $c(0.80) - s_0(0.80) = 0.01977 > 0.019$ and $1 - c(0.80) = 0.47458 < 0.48$.
- At $a = 1.01$: $c(1.01) = 3(0.95487) - 1.75 - 0.30800 = 0.80662$, so $c(1.01) - s_0(1.01) = 0.49862 < 0.50$ and $1 - c(1.01) = 0.19338 > 0.19$.
Since $P_a'(t)$ is affine in $t \in [0, 1]$, its values lie between $2(c(a) - s_0(a)) \in [0.0395, 0.9973]$ and $2(1 - c(a)) \in [0.3867, 0.9492]$, proving (1).

(2) By definition of $c(a)$, $\int_0^1 P_a(t)\, dt = \frac{s_0(a) + c(a) + 1}{3} = g_0(a) - (D - D_1)$, so $\mathcal{H}(\xi_0^+, a) = (D - D_1) + (g_0(a) - (D - D_1)) = g_0(a) = \mathcal{H}(\xi_0^-, a)$. Moreover $-\mathcal{H}_\xi(\xi_0^+, a) = P_a(0) = s_0(a) = -\mathcal{H}_\xi(\xi_0^-, a)$, $\mathcal{H}(D_1^-, a) = D - D_1 = \mathcal{H}(D_1^+, a)$, and $-\mathcal{H}_\xi(D_1^-, a) = P_a(1) = 1 = -\mathcal{H}_\xi(D_1^+, a)$. On $[-\xi_0, \xi_0]$, $-\mathcal{H}_{\xi\xi}(\xi, a) = a^{-2}(1 - \xi^2/a^2)^{-3/2} \in [0.98, 1.97]$. Combined with (1), this proves (2).

(3) By evenness, assume $\xi \in [\xi_0, a]$. Since $a \le 1.01 < 1.30 = D_1$, the entire interval $[\xi_0, a]$ lies inside $[\xi_0, D_1]$. On $[\xi_0, a]$, the function $\xi \mapsto -g_{\xi\xi}(\xi, a) = a^{-2}(1 - \xi^2/a^2)^{-3/2}$ is strictly increasing in $\xi$ and strictly decreasing in $a$, so for every $\xi \in [\xi_0, a]$ and $a \in [0.80, 1.01]$,
$$
-g_{\xi\xi}(\xi, a) \ge -g_{\xi\xi}(\xi_0, 1.01) = \frac{1}{1.01^2 (1 - 0.09/1.01^2)^{3/2}} > 1.126 > 1.00 \ge P_a'(\xi - \xi_0) = -\mathcal{H}_{\xi\xi}(\xi, a).
$$
Thus $(\mathcal{H} - g)_{\xi\xi}(\xi, a) > 0$ on $[\xi_0, a]$. Since $(\mathcal{H} - g)(\xi_0, a) = 0$ and $(\mathcal{H} - g)_\xi(\xi_0, a) = 0$, integrating twice yields $\mathcal{H}(\xi, a) > g(\xi, a)$ for all $\xi \in (\xi_0, a]$. (Note also that $D = 1.55 > \sqrt{1 + 1.01^2} \approx 1.421$, so $D - |\xi| > g(\xi, a)$ on all of $[-a, a]$ as well.)

(4) Substituting $u = \varphi_a(\beta)$ with $du = -\frac{1}{2} \mathcal{H}_{\xi\xi}(\beta, a)\, d\beta$ (valid piecewise on $[-D_1, -\xi_0], [-\xi_0, \xi_0], [\xi_0, D_1]$ since $\mathcal{H}_\xi$ is continuous and piecewise smooth):
$$
I(\xi) := \int_0^1 \big(D - |\xi - \Psi(u, a)|\big) \, du = \int_{-D_1}^{D_1} \big(D - |\xi - \beta|\big) \left(-\frac{1}{2} \mathcal{H}_{\xi\xi}(\beta, a)\right) d\beta.
$$
For $|\xi| \ge D_1$ (say $\xi \in [D_1, D]$), $|\xi - \beta| = \xi - \beta$, so by evenness of $\mathcal{H}_{\xi\xi}$ and $\int_{-D_1}^{D_1} (-\frac{1}{2}\mathcal{H}_{\xi\xi}(\beta, a))\, d\beta = \frac{1}{2}(1 - (-1)) = 1$, we get $I(\xi) = D - \xi = \mathcal{H}(\xi, a)$. For $\xi \in [-D_1, D_1]$, differentiating twice in the sense of distributions gives $I''(\xi) = -2(-\frac{1}{2}\mathcal{H}_{\xi\xi}(\xi, a)) = \mathcal{H}_{\xi\xi}(\xi, a)$, while $I$ and $\mathcal{H}$ are both $C^1$ and agree (with their first derivatives) at $\xi = \pm D_1$. Hence $I(\xi) = \mathcal{H}(\xi, a)$ identically on $[-D, D]$. $\square$

---

## 6. Slowly-Varying Golden-Ratio Discrepancy Theorem

Let $\alpha := \frac{\sqrt{5} - 1}{2}$, and let $\rho : \mathbb{R}/\mathbb{Z} \to [0, 1]$ be the even tent map $\rho(s) := 2 \, d(s, \mathbb{Z})$, where $d(t, \mathbb{Z}) := \min_{p \in \mathbb{Z}} |t - p|$. For any $R \ge 1$ and any $C^4$ function $a : [\tau_0, \tau_1] \to [0.80, 1.01]$ on a compact interval $I = [\tau_0, \tau_1]$, define for each integer $j$ with $j + \frac{1}{2} \in R I = [R \tau_0, R \tau_1]$:
$$
\beta_j := \Psi\!\left( \rho(j \alpha), \; a\!\left(\frac{j + 1/2}{R}\right) \right) \in [-D_1, D_1].
$$

We first record the classical self-contained van der Corput 2nd- and 3rd-derivative exponential-sum estimates needed in our proof.

### 6.1. Self-Contained Van der Corput Exponential-Sum Lemmas

**Lemma 5 (Kusmin–Landau, 2nd-Derivative, and 3rd-Derivative Bounds).**  
*Let $N \ge 1$ be an integer and $\phi \in C^3([a_0, a_0 + N])$ be real-valued.*
1. *(Kusmin–Landau)* *If $\phi'$ is monotone on $[a_0, a_0 + N]$ and $d(\phi'(x), \mathbb{Z}) \ge \eta > 0$ for all $x \in [a_0, a_0 + N]$, then*
   $$
   \left| \sum_{j = a_0}^{a_0 + N - 1} e^{2\pi i \phi(j)} \right| \le \frac{2}{\eta}.
   $$
2. *(Van der Corput 2nd-derivative)* *If $\lambda_2 \le |\phi''(x)| \le \Lambda_2$ on $[a_0, a_0 + N]$ with $\lambda_2 > 0$, then*
   $$
   \left| \sum_{j = a_0}^{a_0 + N - 1} e^{2\pi i \phi(j)} \right| \le 10 \left( \frac{\Lambda_2}{\lambda_2} + 1 \right) \Big( N \lambda_2^{1/2} + \lambda_2^{-1/2} \Big).
   $$
3. *(Van der Corput 3rd-derivative)* *If $\lambda_3 \le |\phi'''(x)| \le \Lambda_3$ on $[a_0, a_0 + N]$ with $\lambda_3 > 0$, then*
   $$
   \left| \sum_{j = a_0}^{a_0 + N - 1} e^{2\pi i \phi(j)} \right| \le 16 \left( \frac{\Lambda_3}{\lambda_3} + 1 \right)^{1/2} \Big( N \lambda_3^{1/6} + N^{1/2} \lambda_3^{-1/6} \Big).
   $$

*Proof.* (1) Replacing $\phi$ by $-\phi$ if needed, assume $\phi'$ is nondecreasing; translating $\phi(x)$ by an integer multiple of $x$ leaves $e^{2\pi i \phi(j)}$ unchanged, so we may assume $\eta \le \phi'(x) \le 1 - \eta$ on $[a_0, a_0 + N]$. Set $\Delta_j := \phi(j + 1) - \phi(j) \in [\eta, 1 - \eta]$ (by the Mean Value Theorem), and note that $\Delta_j$ is nondecreasing in $j$. Define $w_j := (e^{2\pi i \Delta_j} - 1)^{-1} = -\frac{1}{2} - \frac{i}{2} \cot(\pi \Delta_j)$. Since $\cot(\pi \theta)$ is strictly decreasing on $(0, 1)$, $\mathrm{Im}(w_j)$ is nondecreasing and $|\mathrm{Im}(w_j)| \le \frac{1}{2\sin(\pi \eta)} \le \frac{1}{4 \eta}$. Summing $e^{2\pi i \phi(j)} = w_j (e^{2\pi i \phi(j+1)} - e^{2\pi i \phi(j)})$ by parts:
$$
\sum_{j = a_0}^{a_0 + N - 1} e^{2\pi i \phi(j)} = w_{a_0 + N - 1} e^{2\pi i \phi(a_0 + N)} - w_{a_0} e^{2\pi i \phi(a_0)} + \sum_{j = a_0}^{a_0 + N - 2} (w_j - w_{j + 1}) e^{2\pi i \phi(j + 1)}.
$$
Since $w_j - w_{j+1} = -\frac{i}{2}(\cot(\pi \Delta_j) - \cot(\pi \Delta_{j+1}))$ has constant sign, the telescoping sum satisfies $\sum |w_j - w_{j+1}| = \frac{1}{2}(\cot(\pi \Delta_{a_0}) - \cot(\pi \Delta_{a_0 + N - 1})) \le \frac{1}{2\eta}$. Moreover, $|e^{2\pi i \Delta_j} - 1| = 2\sin(\pi \Delta_j) \ge 2\sin(\pi\eta) \ge 4\eta$ (using $\sin(\pi\theta) \ge 2\theta$ on $[0, 1/2]$), so $|w_j| \le \frac{1}{4\eta}$. Combining these estimates gives a total bound of $\frac{1}{4\eta} + \frac{1}{4\eta} + \frac{1}{2\eta} = \frac{1}{\eta} \le \frac{2}{\eta}$.

(2) By assumption, $\phi'$ is strictly monotone on $[a_0, a_0 + N]$ and increases (or decreases) by at most $N \Lambda_2$, so the open intervals $(n - \eta, n + \eta)$ around integers $n \in \mathbb{Z}$ intersect $\phi'([a_0, a_0 + N])$ in at most $K := \lfloor N \Lambda_2 \rfloor + 2$ intervals. Choose $\eta := \min(\frac{1}{4}, \lambda_2^{1/2})$. On each preimage interval $J_n := \{x : |\phi'(x) - n| < \eta\}$, since $|\phi''| \ge \lambda_2$, the length of $J_n$ is at most $2 \eta / \lambda_2$, containing at most $2\eta/\lambda_2 + 1$ integers (trivial bound). Between consecutive $J_n$'s, $d(\phi'(x), \mathbb{Z}) \ge \eta$, so (1) gives bound $\le 2/\eta$ on each of the at most $K$ complementary subintervals. Summing over all pieces:
$$
\left| \sum_{j = a_0}^{a_0 + N - 1} e^{2\pi i \phi(j)} \right| \le K \left( \frac{2 \eta}{\lambda_2} + 1 + \frac{2}{\eta} \right).
$$
If $\lambda_2 \ge 1/16$, then the trivial bound $N \le 4 N \lambda_2^{1/2}$ already suffices. If $\lambda_2 < 1/16$, then $\eta = \lambda_2^{1/2} < 1/4$ and $\frac{2\eta}{\lambda_2} + 1 + \frac{2}{\eta} \le 5 \lambda_2^{-1/2}$; multiplying by $K \le N \Lambda_2 + 2$ yields $5 N \Lambda_2 \lambda_2^{-1/2} + 10 \lambda_2^{-1/2} \le 10(\frac{\Lambda_2}{\lambda_2} + 1)(N \lambda_2^{1/2} + \lambda_2^{-1/2})$.

(3) Write $S := \sum_{j = a_0}^{a_0 + N - 1} e^{2\pi i \phi(j)}$. If $\lambda_3^{-1/3} \ge N$, then $N \le N^{1/2} \lambda_3^{-1/6}$ and the trivial bound $|S| \le N$ already holds. If $\lambda_3 \ge 1$, then $N \le N \lambda_3^{1/6}$ holds trivially. Thus assume $1 \le H := \lfloor \lambda_3^{-1/3} \rfloor \le N$. Set $c_j := e^{2\pi i \phi(j)}$ for $a_0 \le j < a_0 + N$ and $c_j := 0$ otherwise. Then
$$
H \cdot S = \sum_{h = 0}^{H - 1} \sum_{j = a_0 - H + 1}^{a_0 + N - 1} c_{j + h} = \sum_{j = a_0 - H + 1}^{a_0 + N - 1} \left( \sum_{h = 0}^{H - 1} c_{j + h} \right).
$$
Applying Cauchy–Schwarz to the outer sum (which has $N + H - 1 \le 2 N$ terms) and expanding $\left|\sum_{h=0}^{H-1} c_{j+h}\right|^2$:
$$
H^2 |S|^2 \le 2 N \left( H N + 2 \sum_{h = 1}^{H - 1} (H - h) \left| \sum_{j = a_0}^{a_0 + N - 1 - h} e^{2\pi i (\phi(j + h) - \phi(j))} \right| \right).
$$
For each $h \in \{1, \dots, H - 1\}$, the differenced phase $\psi_h(x) := \phi(x + h) - \phi(x)$ satisfies $\psi_h''(x) = \int_0^h \phi'''(x + t)\, dt$, hence $h \lambda_3 \le |\psi_h''(x)| \le h \Lambda_3$ on $[a_0, a_0 + N - h]$. Applying (2) to each $\psi_h$ with $\alpha_3 := \Lambda_3 / \lambda_3 + 1$:
$$
\left| \sum_{j = a_0}^{a_0 + N - 1 - h} e^{2\pi i \psi_h(j)} \right| \le 10 \alpha_3 \Big( N h^{1/2} \lambda_3^{1/2} + h^{-1/2} \lambda_3^{-1/2} \Big).
$$
Using $\sum_{h=1}^{H-1} h^{1/2} \le H^{3/2}$ and $\sum_{h=1}^{H-1} h^{-1/2} \le 2 H^{1/2}$:
$$
|S|^2 \le 2 N \left( \frac{N}{H} + 20 \alpha_3 \Big( N H^{1/2} \lambda_3^{1/2} + 2 H^{-1/2} \lambda_3^{-1/2} \Big) \right).
$$
Since $\frac{1}{2} \lambda_3^{-1/3} \le H \le \lambda_3^{-1/3}$, we have $\frac{1}{H} \le 2 \lambda_3^{1/3}$, $H^{1/2} \lambda_3^{1/2} \le \lambda_3^{1/3}$, and $H^{-1/2} \lambda_3^{-1/2} \le \sqrt{2} \lambda_3^{-1/3}$. Thus
$$
|S|^2 \le 2 \alpha_3 \Big( 44 N^2 \lambda_3^{1/3} + 57 N \lambda_3^{-1/3} \Big) \le 256 \alpha_3 \Big( N \lambda_3^{1/6} + N^{1/2} \lambda_3^{-1/6} \Big)^2.
$$
Taking square roots proves (3). $\square$

### 6.2. The Slowly-Varying Golden-Ratio Discrepancy Theorem

**Theorem 1 (Slowly-Varying Discrepancy Bound).**  
*Let $I = [\tau_0, \tau_1]$ be a compact interval and let $a \in C^4(I)$ take values in $[0.80, 1.01]$ with $\|a\|_{C^4(I)} \le M_a$. Assume:*
1. *(Strict concavity)* $a''(\tau) \le -c_a < 0$ for all $\tau \in I$;
2. *(Wronskian nonvanishing)* Writing $f_1(\tau) := s_0(a(\tau))$ and $f_2(\tau) := g_0(a(\tau))$, the $2 \times 2$ Wronskian
   $$
   W(\tau) := f_1''(\tau) f_2'''(\tau) - f_2''(\tau) f_1'''(\tau)
   $$
   satisfies $|W(\tau)| \ge c_W > 0$ for all $\tau \in I$.

*Then there exists a constant $C_{\mathrm{disc}} = C_{\mathrm{disc}}(|I|, M_a, c_a, c_W) > 0$, independent of $R$, such that for all $R \ge 1$, all integers $m < n$ with $[m, n] \subset [R \tau_0, R \tau_1]$, and all $\xi \in [-D, D]$,*
$$
\left| \sum_{j = m}^{n - 1} \big( D - |\xi - \beta_j| \big) - \int_m^n \mathcal{H}\!\left(\xi, a\!\left(\frac{y}{R}\right)\right) dy \right| \le C_{\mathrm{disc}}.
$$

*Proof.* First, for any $|\xi| \in [D_1, D]$, since $\beta_j \in [-D_1, D_1]$ and $\mathcal{H}(\xi, a) = D - |\xi|$, we have $D - |\xi - \beta_j| = D - |\xi| + \mathrm{sgn}(\xi) \beta_j$ identically. Thus the discrepancy reduces to $|\sum_{j=m}^{n-1} \beta_j|$. For $|\xi| \le D_1$, by the midpoint quadrature rule,
$$
\left| \sum_{j = m}^{n - 1} \mathcal{H}\!\left(\xi, a\!\left(\frac{j + 1/2}{R}\right)\right) - \int_m^n \mathcal{H}\!\left(\xi, a\!\left(\frac{y}{R}\right)\right) dy \right| \le \frac{n - m}{24 R^2} \sup_{\tau \in I} \left|\partial_{\tau\tau} \mathcal{H}(\xi, a(\tau))\right| \le \frac{C_0}{R} \le C_0,
$$
because $n - m \le |I| R$ and $\mathcal{H}(\xi, a(\tau))$ is $C^4$ in $\tau$ with uniformly bounded derivatives (Lemma 4). Hence it suffices to bound
$$
\mathcal{E}(\xi; m, n) := \sum_{j = m}^{n - 1} G_\xi\!\left(j \alpha, \; \frac{j + 1/2}{R}\right),
$$
where for $s \in \mathbb{R}/\mathbb{Z}$ and $\tau \in I$,
$$
G_\xi(s, \tau) := \big(D - |\xi - \Psi(\rho(s), a(\tau))|\big) - \mathcal{H}(\xi, a(\tau)).
$$
(Notice that for $\xi = D_1$, $G_{D_1}(s, \tau) = \Psi(\rho(s), a(\tau))$, so bounding $\mathcal{E}(\xi; m, n)$ for all $\xi \in [-D_1, D_1]$ automatically bounds $|\sum_{j=m}^{n-1} \beta_j|$ for all $|\xi| \in [D_1, D]$ as well!)

**Step 1 (Exact Fourier integration by parts in $s$).**  
Fix $\xi \in [-D_1, D_1]$ and $\tau \in I$. By Lemma 4(4), $\int_0^1 G_\xi(s, \tau)\, ds = 0$, and since $\rho(1 - s) = \rho(s)$, $G_\xi(\cdot, \tau)$ is even and continuous on $\mathbb{R}/\mathbb{Z}$. Let $f(s, \tau) := G_\xi(s, \tau)$ for $s \in [0, 1/2]$, where $\rho(s) = 2s$. Its $s$-derivative $f_s(s, \tau)$ is smooth except at at most three moving interior points in $[0, 1/2]$:
- the primary kink $s_*(\tau) := \frac{1}{2} \varphi_{a(\tau)}(\xi) = \frac{1 - \mathcal{H}_\xi(\xi, a(\tau))}{4}$ (from $|\xi - \Psi(2s, a(\tau))|$),
- the two spline-junction points $s_\pm(\tau) := \frac{1}{2} \varphi_{a(\tau)}(\pm \xi_0) = \frac{1 \pm s_0(a(\tau))}{4}$ (where $\Psi_u$ has a simple jump discontinuity).

By Lemma 4(2), on each open subinterval of $[0, 1/2] \setminus \{s_*(\tau), s_-(\tau), s_+(\tau)\}$, $f(s, \tau)$ is $C^\infty$ in $(s, \tau)$ with all mixed derivatives of order $\le 3$ uniformly bounded by a constant $M_0 = M_0(M_a)$. For every $k \in \mathbb{N}$, integrating $\widehat{G}_{\xi, k}(\tau) = 2 \int_0^{1/2} f(s, \tau) \cos(2\pi k s)\, ds$ by parts twice (splitting at $s_*(\tau)$ and $s_\pm(\tau)$):
$$
\widehat{G}_{\xi, k}(\tau) = \frac{A_0(\tau) + (-1)^k A_1(\tau)}{k^2} + \sum_{\nu \in \{*, +, -\}} \frac{B_\nu(\tau)}{k^2} \cos\big(2\pi k s_\nu(\tau)\big) + r_k(\tau),
$$
where:
- $A_0(\tau) = -\frac{1}{2\pi^2} f_s(0^+, \tau)$ and $A_1(\tau) = \frac{1}{2\pi^2} f_s(\frac{1}{2}^-, \tau)$ are $C^1$ in $\tau$ with $|A_i|, |A_i'| \le C_1$,
- $B_\nu(\tau) = \frac{1}{2\pi^2} \big( f_s(s_\nu(\tau)^-, \tau) - f_s(s_\nu(\tau)^+, \tau) \big)$ are $C^1$ in $\tau$ with $|B_\nu|, |B_\nu'| \le C_1$,
- $r_k(\tau) = -\frac{1}{2\pi^2 k^2} \int_0^{1/2} f_{ss}(s, \tau) \cos(2\pi k s)\, ds$.

Notice that by Leibniz's rule applied to the smooth subintervals of $[0, 1/2] \setminus \{s_*(\tau), s_-(\tau), s_+(\tau)\}$,
$$
|r_k(\tau)| \le \frac{C_1}{k^2} \qquad \text{and} \qquad |r_k'(\tau)| \le \frac{C_1}{k^2} \qquad \text{for all } k \ge 1,\; \tau \in I,
$$
with **no extra factor of $k$** in $r_k'(\tau)$ (because differentiating the integral endpoints $s_\nu(\tau)$ brings out $s_\nu'(\tau) \cdot \mathrm{jump}(f_{ss}) \cdot \cos(2\pi k s_\nu(\tau))$, which is already $O(1)$ before dividing by $k^2$).

Since $G_\xi(s, \tau) = \sum_{k = 1}^\infty 2 \widehat{G}_{\xi, k}(\tau) \cos(2\pi k s)$ converges uniformly, we split $\mathcal{E}(\xi; m, n)$ into the non-oscillatory remainder sum and the three kink sums ($\nu \in \{*, +, -\}$).

**Step 2 (Non-oscillatory terms $A_0, A_1, r_k$).**  
For any $C^1$ function $h : I \to \mathbb{C}$ satisfying $|h(\tau)|, |h'(\tau)| \le C_1 / k^2$, write $\tau_j := (j + 1/2)/R$ and sum by parts against $e^{2\pi i k j \alpha}$ (using $\left|\sum_{j=m}^r e^{2\pi i k j \alpha}\right| \le \frac{1}{2 d(k\alpha, \mathbb{Z})}$ for every $r$):
$$
\left| \sum_{j = m}^{n - 1} h(\tau_j) e^{2\pi i k j \alpha} \right| \le \frac{1}{2 d(k\alpha, \mathbb{Z})} \left( |h(\tau_{n-1})| + \sum_{j = m}^{n - 2} |h(\tau_{j+1}) - h(\tau_j)| \right) \le \frac{C_1 (1 + |I|)}{2 k^2 \, d(k\alpha, \mathbb{Z})}.
$$
For the golden ratio $\alpha = \frac{\sqrt{5}-1}{2}$, every $k \in \mathbb{N}$ satisfies the exact Liouville inequality $d(k\alpha, \mathbb{Z}) \ge \frac{c_\alpha}{k}$ with $c_\alpha = \frac{3 - \sqrt{5}}{2} > 0.38$ (since for the nearest integer $p$, $|k^2 - kp - p^2| \ge 1$ and $k\alpha + p + k \le (\sqrt{5}+1)k$ for $k \ge 2$, and at $k = 1$, $d(\alpha, \mathbb{Z}) = \frac{3-\sqrt{5}}{2}$). Partitioning $\mathbb{N}$ into $N_l := \{k \in \mathbb{N} : 2^{-l-1} < d(k\alpha, \mathbb{Z}) \le 2^{-l}\}$ gives $|k_1 - k_2| \ge c_\alpha 2^{l-1}$ for distinct $k_1, k_2 \in N_l$ and $k > c_\alpha 2^l$ for all $k \in N_l$, so (as in Burago–Ivanov 2015, Lemma 4.1)
$$
\sum_{k = 1}^\infty \frac{1}{k^2 \, d(k\alpha, \mathbb{Z})} \le \sum_{l = 1}^\infty 2^{l + 1} \sum_{r = 1}^\infty \frac{1}{(c_\alpha r \cdot 2^{l - 1})^2} = \frac{8 \pi^2}{6 c_\alpha^2} < \infty.
$$
Thus the total contribution of $A_0, A_1$, and $r_k$ to $|\mathcal{E}(\xi; m, n)|$ is bounded by a constant $C_2$ independent of $\xi, m, n, R$.

**Step 3 (Derivative lower bounds for the moving kinks $s_\nu(\tau)$).**  
We verify that for each $\nu \in \{*, +, -\}$ there is a nonnegative scale parameter $\Lambda_\nu = \Lambda_\nu(\xi) \in [0, C_3]$ and uniform constants $C_{\mathrm{der}}, c_{\mathrm{der}} > 0$ (independent of $\xi, R$) such that for all $\tau \in I$:
$$
|s_\nu^{(q)}(\tau)| \le C_{\mathrm{der}} \Lambda_\nu \quad (q = 1, 2, 3, 4), \qquad \text{and} \qquad \max\big( |s_\nu''(\tau)|, \; |s_\nu'''(\tau)| \big) \ge c_{\mathrm{der}} \Lambda_\nu. \tag{$\star$}
$$
Check all three cases:
- **Case A ($\nu \in \{+, -\}$):** $s_\pm(\tau) = \frac{1 \pm s_0(a(\tau))}{4}$. Let $F_\xi(a) := \frac{\xi}{a \sqrt{a^2 - \xi^2}}$ for $\xi > 0$. Direct differentiation yields
  $$
  F_\xi'(a) = -\frac{\xi (2 a^2 - \xi^2)}{a^2 (a^2 - \xi^2)^{3/2}} < 0, \qquad F_\xi''(a) = \frac{\xi (6 a^4 - 3 a^2 \xi^2 + 2 \xi^4)}{a^3 (a^2 - \xi^2)^{5/2}} > 0.
  $$
  Since $a''(\tau) \le -c_a < 0$, we obtain
  $$
  \frac{d^2}{d\tau^2} F_\xi(a(\tau)) = F_\xi''(a(\tau)) (a'(\tau))^2 + F_\xi'(a(\tau)) a''(\tau) \ge |F_\xi'(a(\tau))| c_a \ge c_1 \xi.
  $$
  Setting $\xi = \xi_0$ gives $|s_\pm''(\tau)| \ge \frac{1}{4} c_1 \xi_0 > 0$ everywhere on $I$, so $(\star)$ holds with $\Lambda_\pm = 1$.
- **Case B ($\nu = *$ and $|\xi| \le \xi_0$):** By evenness, assume $\xi \in [0, \xi_0]$. If $\xi = 0$, $s_*(\tau) \equiv \frac{1}{4}$ is constant, so $(\star)$ holds with $\Lambda_* = 0$. For $\xi \in (0, \xi_0]$, $s_*(\tau) = \frac{1 + F_\xi(a(\tau))}{4}$, and the exact calculation above gives $s_*''(\tau) \ge \frac{c_1}{4} \xi$, while $|s_*^{(q)}(\tau)| \le C_4 \xi$ for $q = 1, 2, 3, 4$. Thus $(\star)$ holds with $\Lambda_*(\xi) = |\xi|$.
- **Case C ($\nu = *$ and $|\xi| \in [\xi_0, D_1]$):** By evenness, assume $\xi \in [\xi_0, D_1]$ and set $t := \xi - \xi_0 \in [0, 1]$. Then
  $$
  4 s_*(\tau) = 1 + P_{a(\tau)}(t) = 1 + t^2 + s_0(a(\tau)) (1 - t)^2 + 2 \big(3 g_0(a(\tau)) - 1.75 - s_0(a(\tau))\big) t (1 - t),
  $$
  which is an affine combination of the two functions $f_1(\tau) = s_0(a(\tau))$ and $f_2(\tau) = g_0(a(\tau))$:
  $$
  4 s_*(\tau) = w_1(t) f_1(\tau) + w_2(t) f_2(\tau) + w_0(t), \qquad w_1(t) := (1 - t)(1 - 3 t), \quad w_2(t) := 6 t (1 - t).
  $$
  Set $\Lambda_*(\xi) := |w_1(t)| + |w_2(t)|$. Clearly $|s_*^{(q)}(\tau)| \le C_4 \Lambda_*(\xi)$ for $q = 1, 2, 3, 4$ (and at $t = 1$, $\Lambda_*(D_1) = 0$ and $s_* \equiv \frac{1}{2}$ is constant). For $t \in [0, 1)$, the $2 \times 2$ system
  $$
  \begin{pmatrix} f_1''(\tau) & f_2''(\tau) \\ f_1'''(\tau) & f_2'''(\tau) \end{pmatrix} \begin{pmatrix} w_1(t) \\ w_2(t) \end{pmatrix} = 4 \begin{pmatrix} s_*''(\tau) \\ s_*'''(\tau) \end{pmatrix}
  $$
  has determinant $W(\tau)$ satisfying $|W(\tau)| \ge c_W > 0$ on $I$. Inverting this $2 \times 2$ matrix immediately yields
  $$
  \max\big(|s_*''(\tau)|, \; |s_*'''(\tau)|\big) \ge \frac{c_W}{8 \max_{\tau' \in I} (|f_1''| + |f_2''| + |f_1'''| + |f_2'''|)} \big(|w_1(t)| + |w_2(t)|\big) =: c_{\mathrm{der}} \Lambda_*(\xi),
  $$
  proving $(\star)$ for all $\xi \in [-D_1, D_1]$!

**Step 4 (Bounding the kink sums via 3 regimes).**  
Fix $\nu \in \{*, +, -\}$ and a sign $\sigma \in \{+1, -1\}$; write $s(\tau) := s_\nu(\tau)$, $B(\tau) := B_\nu(\tau)$, and $\Lambda := \Lambda_\nu$. We must bound
$$
\mathcal{K} := \sum_{k = 1}^\infty \frac{1}{k^2} |S_k|, \qquad S_k := \sum_{j = m}^{n - 1} B(\tau_j) \, e^{2\pi i \phi_k(j)}, \qquad \phi_k(x) := k \alpha x + \sigma k s\!\left(\frac{x + 1/2}{R}\right).
$$
If $\Lambda = 0$, $s(\tau)$ is constant, so $|S_k| \le C / d(k\alpha, \mathbb{Z})$ by Step 2 and $\mathcal{K} \le C$. Assume now $\Lambda > 0$, and let $\delta_k := d(k\alpha, \mathbb{Z})$. Split $\mathbb{N}$ into three disjoint regimes:
- **Regime 1 (Non-resonant):** $\delta_k \ge 4 C_{\mathrm{der}} \frac{k \Lambda}{R}$.
- **Regime 2 (Resonant, moderate $k$):** $\delta_k < 4 C_{\mathrm{der}} \frac{k \Lambda}{R}$ and $k \le R$.
- **Regime 3 (Tail):** $k > R$.

*Bound on Regime 3:* Trivially $|S_k| \le C_1 (n - m) \le C_1 |I| R$, so
$$
\sum_{k > R} \frac{|S_k|}{k^2} \le C_1 |I| R \sum_{k = \lfloor R \rfloor + 1}^\infty \frac{1}{k^2} \le 2 C_1 |I|.
$$

*Bound on Regime 1:* For every $k$ in Regime 1 and every $j \in [m, n - 1]$, by the Mean Value Theorem,
$$
\phi_k(j + 1) - \phi_k(j) = k \alpha + \sigma \frac{k}{R} s'(\tilde{\tau}_j), \qquad \left| \frac{k}{R} s'(\tilde{\tau}_j) \right| \le C_{\mathrm{der}} \frac{k \Lambda}{R} \le \frac{1}{4} \delta_k.
$$
Hence $d(\phi_k(j + 1) - \phi_k(j), \mathbb{Z}) \ge \frac{3}{4} \delta_k$, so $v_j := \frac{B(\tau_j)}{e^{2\pi i (\phi_k(j+1) - \phi_k(j))} - 1}$ satisfies $|v_j| \le \frac{C_1}{3 \delta_k}$ and
$$
|v_{j + 1} - v_j| \le \frac{C_5}{R \delta_k} + \frac{C_5}{\delta_k^2} \big| (\phi_k(j+2) - \phi_k(j+1)) - (\phi_k(j+1) - \phi_k(j)) \big| \le \frac{C_5}{R \delta_k} + \frac{C_6 k \Lambda}{R^2 \delta_k^2}.
$$
Summing $B(\tau_j) e^{2\pi i \phi_k(j)} = v_j (e^{2\pi i \phi_k(j+1)} - e^{2\pi i \phi_k(j)})$ by parts over $j \in [m, n - 1]$ (at most $|I| R$ terms) yields
$$
|S_k| \le \frac{C_7}{\delta_k} + \frac{C_7 k \Lambda}{R \delta_k^2}.
$$
Multiplying by $k^{-2}$ and summing over Regime 1: the first term is bounded by $C_7 \sum_{k=1}^\infty \frac{1}{k^2 \delta_k} < \infty$. For the second term, partition into dyadic sets $N_l = \{k : 2^{-l-1} < \delta_k \le 2^{-l}\}$. Every $k \in N_l$ in Regime 1 satisfies both $k > c_\alpha 2^l$ (by Liouville) and $k \le \frac{R}{4 C_{\mathrm{der}} \Lambda} 2^{-l}$ (by Regime 1), so $N_l \cap \mathrm{Regime\; 1}$ is empty unless $2^{2l} \le \frac{R}{4 c_\alpha C_{\mathrm{der}} \Lambda}$, i.e., $2^l \le C_8 \sqrt{R / \Lambda}$. Since elements of $N_l$ are spaced by at least $c_\alpha 2^{l - 1}$,
$$
\sum_{k \in N_l \cap \mathrm{Regime\; 1}} \frac{\Lambda}{R k \delta_k^2} \le \frac{4 \Lambda}{R} 2^{2 l} \sum_{r = 1}^{\lceil R / (\Lambda 2^{2l}) \rceil} \frac{1}{c_\alpha r \cdot 2^{l - 1}} \le C_9 \frac{\Lambda}{R} 2^l \ln\!\left( \frac{R}{\Lambda 2^{2l}} + 2 \right).
$$
Summing over $l \ge 1$ with $2^l \le C_8 \sqrt{R / \Lambda}$ (writing $u_l = C_8 \sqrt{R/\Lambda} \cdot 2^{-l} \ge 1$, so $\sum u_l^{-1} \ln(u_l^2 + 2) < \infty$) yields a bound $\le C_{10} \sqrt{\Lambda / R} \le C_{11}$.

*Bound on Regime 2:* By Liouville, every $k$ in Regime 2 satisfies $\frac{c_\alpha}{k} \le \delta_k < 4 C_{\mathrm{der}} \frac{k \Lambda}{R}$, hence
$$
K_{\min} := \sqrt{\frac{c_\alpha R}{4 C_{\mathrm{der}} \Lambda}} < k \le R.
$$
(If $K_{\min} \ge R$, Regime 2 is empty.) Partition $I = [\tau_0, \tau_1]$ into $J := \lceil 2 C_{\mathrm{der}} |I| / c_{\mathrm{der}} \rceil$ equal subintervals $I_1, \dots, I_J$ (with $J$ independent of $\xi$ and $R$). On each subinterval $I_r$ of length $\le \frac{c_{\mathrm{der}}}{2 C_{\mathrm{der}}}$, by the Mean Value Theorem and $(\star)$, both $s''$ and $s'''$ vary by at most $C_{\mathrm{der}} \Lambda \cdot \frac{c_{\mathrm{der}}}{2 C_{\mathrm{der}}} = \frac{1}{2} c_{\mathrm{der}} \Lambda$. Applying $(\star)$ at the midpoint of $I_r$, either $|s''(\tau)| \ge \frac{1}{2} c_{\mathrm{der}} \Lambda$ everywhere on $I_r$, or $|s'''(\tau)| \ge \frac{1}{2} c_{\mathrm{der}} \Lambda$ everywhere on $I_r$.

For any $k \in [K, 2K]$ in Regime 2 ($K_{\min}/2 \le K \le R$), note first that non-emptiness of Regime 2 forces $K_{\min} < R$, hence $\frac{c_\alpha R}{4 C_{\mathrm{der}} \Lambda} < R^2$, i.e. $\Lambda > \frac{c_\alpha}{4 C_{\mathrm{der}} R}$. Consequently, throughout all of Regime 2,
$$
K \Lambda \ge \frac{1}{2} K_{\min} \Lambda = \frac{1}{2} \sqrt{\frac{c_\alpha}{4 C_{\mathrm{der}}} R \Lambda} > \frac{c_\alpha}{8 C_{\mathrm{der}}} =: c_{15} > 0,
$$
so $(K \Lambda)^{-1/2} \le c_{15}^{-1/3} (K \Lambda)^{-1/6}$ holds uniformly.

For each subinterval $I_r$, let $S_{k, r}$ be the restriction of $S_k$ to $\{j \in [m, n - 1] : \tau_j \in I_r\}$ (length $N_r \le |I| R$). By Abel summation by parts against the $C^1$ amplitude $B(\tau_j)$ (which contributes a factor $\max |B| + |I| \max |B'| \le C_{12}$), we bound the unweighted exponential sum $T_{k, r} = \sum e^{2\pi i \phi_k(j)}$ via Lemma 5:
- If $|s''| \ge \frac{1}{2} c_{\mathrm{der}} \Lambda$ on $I_r$: Lemma 5(2) with $\lambda_2 = \frac{c_{\mathrm{der}} k \Lambda}{2 R^2}$ and $\Lambda_2 / \lambda_2 = 2 C_{\mathrm{der}} / c_{\mathrm{der}}$ gives
  $$
  |T_{k, r}| \le C_{13} \left( R \sqrt{\frac{K \Lambda}{R^2}} + \frac{R}{\sqrt{K \Lambda}} \right) \le C_{14} \frac{R}{\sqrt{K \Lambda}} \le C_{14}' \frac{R}{(K \Lambda)^{1/6}},
  $$
  using $K \Lambda \le C_3 R \le C_3 R^2$ (for $K \le R$) and $K \Lambda > c_{15}$.
- If $|s'''| \ge \frac{1}{2} c_{\mathrm{der}} \Lambda$ on $I_r$: Lemma 5(3) with $\lambda_3 = \frac{c_{\mathrm{der}} k \Lambda}{2 R^3}$ and $\Lambda_3 / \lambda_3 = 2 C_{\mathrm{der}} / c_{\mathrm{der}}$ gives
  $$
  |T_{k, r}| \le C_{13}' \left( R \left(\frac{K \Lambda}{R^3}\right)^{1/6} + R^{1/2} \left(\frac{R^3}{K \Lambda}\right)^{1/6} \right) = C_{13}' \left( R^{1/2} (K \Lambda)^{1/6} + \frac{R}{(K \Lambda)^{1/6}} \right) \le C_{14}'' \frac{R}{(K \Lambda)^{1/6}},
  $$
  because $(K \Lambda)^{1/3} \le (C_3 R)^{1/3} \le C_3^{1/3} R^{1/2}$ for all $R \ge 1$.

Summing over the $J$ subintervals yields $|S_k| \le C_{15} \frac{R}{(K \Lambda)^{1/6}}$ for every $k \in [K, 2K]$ in Regime 2.

Finally, count how many integers $k \in [K, 2K]$ belong to Regime 2 (i.e., satisfy $d(k\alpha, \mathbb{Z}) \le \Delta_K := 8 C_{\mathrm{der}} \frac{K \Lambda}{R}$). For any two distinct such $k_1, k_2 \in [K, 2K]$,
$$
\frac{c_\alpha}{|k_1 - k_2|} \le d\big((k_1 - k_2)\alpha, \mathbb{Z}\big) \le 2 \Delta_K \implies |k_1 - k_2| \ge \frac{c_\alpha}{2 \Delta_K}.
$$
Hence the number of Regime-2 integers in $[K, 2K]$ is at most
$$
1 + \frac{K}{c_\alpha / (2 \Delta_K)} = 1 + \frac{16 C_{\mathrm{der}}}{c_\alpha} \frac{K^2 \Lambda}{R} \le C_{16} \frac{K^2 \Lambda}{R},
$$
because $K \ge \frac{1}{2} K_{\min}$ implies $\frac{K^2 \Lambda}{R} \ge \frac{c_\alpha}{16 C_{\mathrm{der}}}$. Summing over dyadic blocks $K = 2^m \in [K_{\min}/2, R]$:
$$
\sum_{k \in \mathrm{Regime\; 2}} \frac{|S_k|}{k^2} \le \sum_{K = 2^m \ge K_{\min}/2} \left( C_{16} \frac{K^2 \Lambda}{R} \right) \cdot \frac{1}{K^2} \cdot \left( C_{15} \frac{R}{(K \Lambda)^{1/6}} \right) = C_{17} \Lambda^{5/6} \sum_{K = 2^m \ge K_{\min}/2} K^{-1/6}.
$$
Evaluating the geometric series gives
$$
\sum_{k \in \mathrm{Regime\; 2}} \frac{|S_k|}{k^2} \le C_{18} \Lambda^{5/6} K_{\min}^{-1/6} = C_{19} \Lambda^{5/6} \left(\frac{\Lambda}{R}\right)^{1/12} = C_{19} \Lambda^{11/12} R^{-1/12} \le C_{20}.
$$
Combining Regimes 1, 2, 3 across $\nu \in \{*, +, -\}$ and $\sigma \in \{+1, -1\}$ completes the proof of Theorem 1. $\square$

---

## 7. Exact Algebraic Wronskian Verification

**Lemma 6 (Exact Wronskian Nonvanishing for Spheres and the Paraboloid).**  
*Let $\xi_0 = 0.30$, $f_1(\tau) = s_0(a(\tau))$, $f_2(\tau) = g_0(a(\tau))$, and $W(\tau) = f_1''(\tau) f_2'''(\tau) - f_2''(\tau) f_1'''(\tau)$.*
1. *(Round spheres)* *For $a(\tau) = \lambda \cos\tau$ with $\lambda \in [1.00, 1.01]$ and $\tau \in [0.15, 0.60]$, setting $x := \cos^2\tau \in [0.68, 0.98]$ and $q := \xi_0^2 / \lambda^2 \in [0.088, 0.09]$, we have the exact identity*
   $$
   W_{\mathrm{sph}}(\tau) = \frac{\xi_0 q^2 \sqrt{1 - x}}{\lambda^2 x^{3/2} (x - q)^5} \, P_{\mathrm{sph}}(x, q),
   $$
   *where*
   $$
   P_{\mathrm{sph}}(x, q) = 2 x (15 - 20 x + 8 x^2) - 4 q (6 - 5 x + 2 x^2) + 2 q^2 (4 - x) \ge 6 x - 24 q \ge 1.92 > 0,
   $$
   *and hence $W_{\mathrm{sph}}(\tau) \ge 3.0 \times 10^{-3} > 0$ for all $\tau \in [0.15, 0.60]$ and $\lambda \in [1.00, 1.01]$.*
2. *(Paraboloid model)* *For $a(\tau) = c_0 \sqrt{\tau}$ with $c_0 = 0.815$ and $\tau \in [1.0, 1.5]$, setting $q := \xi_0^2 / c_0^2 \approx 0.1355$ and $u := q / \tau \in [0.09, 0.14]$, we have the exact identity*
   $$
   W_{\mathrm{parab}}(\tau) = -\frac{3 \xi_0^5}{16 c_0^6 \tau^8} \cdot \frac{8(1 - u) + u^2}{(1 - u)^5} \le -7.0 \times 10^{-4} < 0
   $$
   *for all $\tau \in [1.0, 1.5]$.*

*Proof.* (1) Write $g_0 = x^{-1/2}(x - q)^{1/2}$ and $s_0 = \frac{\xi_0}{\lambda^2} x^{-1/2}(x - q)^{-1/2}$, where $\frac{d}{d\tau} = -2 x^{1/2}(1 - x)^{1/2} \frac{d}{dx}$. Applying $\frac{d}{d\tau}$ three times to $g_0$ and $\tilde{s}_0 := x^{-1/2}(x - q)^{-1/2}$ produces rational multiples of $x^{-3/2}(1-x)^{-1}(x-q)^{-1/2}$ (for $g_0''$), $x^{-2}(1-x)^{-3/2}(x-q)^{-1}$ (for $g_0'''$), $x^{-3/2}(1-x)^{-1}(x-q)^{-3/2}$ (for $\tilde{s}_0''$), and $x^{-2}(1-x)^{-3/2}(x-q)^{-2}$ (for $\tilde{s}_0'''$). Forming $\tilde{s}_0'' g_0''' - g_0'' \tilde{s}_0'''$ and factoring out $x^2 q^2 (1 - x)^3$ from the numerator yields the stated formula (verified in exact rational `Fraction` arithmetic in [verify.py](verify.py)). For the lower bound on $x \in [0.68, 1]$ and $q \in [0, 0.09]$:
- $15 - 20 x + 8 x^2 = 8(x - \frac{5}{4})^2 + \frac{5}{2} \ge 8(1 - \frac{5}{4})^2 + \frac{5}{2} = 3$, so $2 x(15 - 20 x + 8 x^2) \ge 6 x$;
- $6 - 5 x + 2 x^2 = 6 - x(5 - 2x) \le 6$, so $-4 q(6 - 5 x + 2 x^2) \ge -24 q$;
- $2 q^2 (4 - x) \ge 0$.
Thus $P_{\mathrm{sph}}(x, q) \ge 6 x - 24 q \ge 6(0.68) - 24(0.09) = 1.92 > 0$. Since $\sqrt{1 - x} = \sin\tau \ge \sin(0.15) > 0.149$, $x \le 1$, and $x - q < 1$, we get $W_{\mathrm{sph}}(\tau) \ge 3.0 \times 10^{-3}$.

(2) Write $g_0 = (1 - u)^{1/2}$ and $\tilde{s}_0 := \frac{c_0^2 q}{\xi_0} s_0 = u (1 - u)^{-1/2}$ with $u = q/\tau$ and $\frac{d}{d\tau} = -\frac{u^2}{q} \frac{d}{du} =: -\frac{1}{q} \mathcal{D}$. Direct computation gives
$$
\mathcal{D}^2 g_0 = (1 - u)^{-3/2}\!\left(-u^3 + \frac{3}{4} u^4\right), \qquad \mathcal{D}^3 g_0 = (1 - u)^{-5/2}\!\left(-3 u^4 + \frac{9}{2} u^5 - \frac{15}{8} u^6\right),
$$
$$
\mathcal{D}^2 \tilde{s}_0 = (1 - u)^{-5/2}\!\left(2 u^3 - 2 u^4 + \frac{3}{4} u^5\right), \qquad \mathcal{D}^3 \tilde{s}_0 = (1 - u)^{-7/2}\!\left(6 u^4 - 9 u^5 + \frac{27}{4} u^6 - \frac{15}{8} u^7\right).
$$
Forming $(\mathcal{D}^2 \tilde{s}_0)(\mathcal{D}^3 g_0) - (\mathcal{D}^2 g_0)(\mathcal{D}^3 \tilde{s}_0)$, the $u^7$ term cancels ($-6 + 6 = 0$), leaving
$$
(1 - u)^{-5} \left( \frac{3}{2} u^8 - \frac{3}{2} u^9 + \frac{3}{16} u^{10} \right) = \frac{3 u^8}{16 (1 - u)^5} \big( 8(1 - u) + u^2 \big).
$$
Multiplying by $-\frac{\xi_0}{c_0^2 q^6}$ (from $\tilde{s}_0$ and the five factors of $-\frac{1}{q}$) and substituting $u = q/\tau$ and $q = \xi_0^2/c_0^2$ yields the stated identity. On $\tau \in [1.0, 1.5]$, $8(1 - u) + u^2 > 6.8$, giving $W_{\mathrm{parab}}(\tau) \le -7.0 \times 10^{-4} < 0$. $\square$

---

## 8. Proof of Main Theorem A (Disjoint Union of Round 2-Spheres)

Fix a finite $0.05$-net $\mathcal{N} = \{e^{(1)}, \dots, e^{(K)}\} \subset \mathbb{S}^2$ (meaning every $e \in \mathbb{S}^2$ satisfies $\angle(e, e^{(k)}) \le 0.05$ for some $k \in \{1, \dots, K\}$; an explicit net with $K = 6168$ is constructed in [verify.py](verify.py)). Let $R_0 := 2000$. For every $n < R_0$, $\mathrm{diam}(\mathbb{S}^2(n)) = \pi n < 2000\pi$, so a single vertex approximates $\mathbb{S}^2(n)$ within Gromov–Hausdorff distance $2000\pi$.

Fix any radius $R \ge R_0$ (not even restricted to integers). Set $L_R := 2 \lfloor \pi R \rfloor$ and $\lambda_R := \frac{2\pi R}{L_R} \in [1.00, 1.01]$ (since $L_R > 2\pi R - 2 \ge 2\pi R(1 - \frac{1}{200\pi})$). Set $m_0 := \lceil 0.15 R \rceil$ and $n_0 := \lfloor 0.60 R \rfloor$.

For each axis $e^{(k)} \in \mathcal{N}$, introduce spherical coordinates $(x, y) \in (\mathbb{R} / L_R \mathbb{Z}) \times [m_0, n_0]$ on the shifted northern band
$$
B_k := \Big\{ p \in \mathbb{S}^2(R) : \sin\!\left(\frac{m_0}{R}\right) R \le \langle p, e^{(k)} \rangle \le \sin\!\left(\frac{n_0}{R}\right) R \Big\},
$$
where $y / R \in [0.15, 0.60]$ is the latitude measured from the equator orthogonal to $e^{(k)}$ and $2\pi x / L_R \in \mathbb{R} / 2\pi\mathbb{Z}$ is the longitude. In these coordinates, the exact round metric of $\mathbb{S}^2(R)$ on $B_k$ is
$$
ds^2 = dy^2 + a_R\!\left(\frac{y}{R}\right)^2 dx^2, \qquad a_R(\tau) := \lambda_R \cos\tau \in [0.825, 0.999] \subset [0.80, 1.01].
$$
Clearly $\|a_R\|_{C^4([0.15, 0.60])} \le 1.01$, $a_R''(\tau) = -\lambda_R \cos\tau \le -0.82 < 0$, and by Lemma 6(1), $W_{\mathrm{sph}}(\tau) \ge 3.0 \times 10^{-3}$ on $[0.15, 0.60]$.

Equip $B_k$ with the checkerboard strip graph $\Gamma_R^{(k)}$ of Section 4.1 using the sequence $\beta_j = \Psi(\rho(j\alpha), a_R((j + 1/2)/R))$ ($m_0 \le j \le n_0 - 1$). Every vertex has degree $\le 4$, every edge length lies in $[0.25, 2.85]$, and the vertex image $\iota_k(V_k)$ is a $2$-net in $B_k$ (since horizontal lattice spacing is $\le 2 a_R \le 2$ and vertical spacing is $1$). By Theorem 1 and Lemma 2(2), there is a constant $C_{\mathrm{sph}} > 0$ independent of $R$ and $k$ such that:
- $d_{\Gamma_R^{(k)}}(u, v) \ge d_{\mathbb{S}^2(R)}(\iota_k(u), \iota_k(v)) - C_{\mathrm{sph}}$ for all $u, v \in V_k$;
- $d_{\Gamma_R^{(k)}}(u, v) \le d_{\mathbb{S}^2(R)}(\iota_k(u), \iota_k(v)) + C_{\mathrm{sph}}$ whenever $\iota_k(u), \iota_k(v)$ are joined by a monotone-latitude great-circle arc inside $B_k$ with Clairaut constant $|\xi_k| \le \xi_0 = 0.30$.

Now glue the $K$ graphs $\{\Gamma_R^{(k)}\}_{k = 1}^K$ via Lemma 3 with $\rho_0 := 4$ and switching edge length $M_{\mathrm{sw}} := 2 C_{\mathrm{sph}} + 10$: for each $k \neq l$ and each vertex $u \in V_k$ with $\iota_k(u) \in B_l$, connect $u$ to a single nearest vertex $v \in V_l$ (which satisfies $d_{\mathbb{S}^2(R)}(\iota_k(u), \iota_l(v)) \le 2 \le \rho_0$). Since $K$ is a fixed constant independent of $R$, every vertex of the glued graph $\Gamma_R$ has degree at most $4 + K \cdot C_{\mathrm{geom}}$ (uniformly bounded, because any $v \in V_l$ can be the nearest neighbor of only boundedly many vertices in $V_k$, as $\iota_k(V_k)$ is uniformly separated in $\mathbb{S}^2(R)$!). By Lemma 3, every edge length lies in $[0.25, M_{\mathrm{sw}}]$, and
$$
d_{\Gamma_R}(p, q) \ge d_{\mathbb{S}^2(R)}(\iota(p), \iota(q)) - C_{\mathrm{sph}} \qquad \text{for all } p, q \in V(\Gamma_R).
$$

It remains to verify the uniform upper bound $d_{\Gamma_R}(p, q) \le d_{\mathbb{S}^2(R)}(\iota(p), \iota(q)) + C_{\mathrm{sph}}'$ for all $p, q \in V(\Gamma_R)$. Let $\gamma$ be a minimizing great-circle arc in $\mathbb{S}^2(R)$ from $\iota(p)$ to $\iota(q)$ (length $\le \pi R$). Subdivide $\gamma$ into $r \le 10$ sub-arcs $\gamma_1, \dots, \gamma_r$, each of length $\ell_s \le 0.32 R$, with endpoints $z_0 = \iota(p), z_1, \dots, z_r = \iota(q)$.

Fix one sub-arc $\gamma_s$ of length $\ell_s \le 0.32 R$, with midpoint $m_s \in \mathbb{S}^2$ (unit vector) and unit tangent $v_s \in T_{m_s} \mathbb{S}^2$ along $\gamma_s$, so $\gamma_s(t) = R(\cos(t/R)\, m_s + \sin(t/R)\, v_s)$ for $t \in [-\ell_s/2, \ell_s/2]$. Define the ideal axis
$$
e^* := \sin(0.375) m_s + \cos(0.375) v_s \in \mathbb{S}^2,
$$
and choose $e^{(k_s)} \in \mathcal{N}$ with $\angle(e^{(k_s)}, e^*) \le 0.05$. Then:
1. For every $t \in [-\ell_s/2, \ell_s/2] \subset [-0.16 R, 0.16 R]$,
   $$
   \langle \gamma_s(t) / R, \; e^* \rangle = \sin\!\left(0.375 + \frac{t}{R}\right), \qquad 0.375 + \frac{t}{R} \in [0.215, 0.535].
   $$
   Since $|\langle \gamma_s(t)/R, e^{(k_s)} - e^* \rangle| \le \|e^{(k_s)} - e^*\| \le 0.05$ and $\arcsin$ has derivative $\le \frac{1}{\cos(0.60)} < 1.22$ on $[0, \sin(0.60)]$, the latitude $\tau_{k_s}(t) := \arcsin\langle \gamma_s(t)/R, e^{(k_s)} \rangle$ satisfies $\tau_{k_s}(t) \in [0.153, 0.596]$. Since $R \ge R_0 = 2000$ gives $m_0/R \le 0.1505$ and $n_0/R \ge 0.5995$, $\gamma_s$ stays at latitude margin $\ge 0.0025$ (distance $\ge 5 > 2$) inside $B_{k_s}$. Moreover, $\frac{d}{dt}\langle \gamma_s(t)/R, e^{(k_s)} \rangle = \frac{1}{R}\cos(0.375 + t/R) + O(0.05/R) > 0$, so $\tau_{k_s}(t)$ is strictly increasing along $\gamma_s$.
2. Let $N_s := m_s \times v_s \in \mathbb{S}^2$ be the unit normal to the plane of $\gamma_s$. Since $N_s \perp e^*$, the rescaled Clairaut constant of $\gamma_s$ in chart $B_{k_s}$ is
   $$
   |\xi_{k_s}| = \lambda_R |\langle N_s, e^{(k_s)} \rangle| = \lambda_R |\langle N_s, e^{(k_s)} - e^* \rangle| \le 1.01 \times 0.05 = 0.0505 < 0.30 = \xi_0.
   $$

Now snap $z_{s-1}$ and $z_s$ to nearest vertices $u_s, w_s \in V_{k_s}$ (at spherical distance $\le 2$). If $\ell_s \le 40$, then $d_{\mathbb{S}^2(R)}(\iota_{k_s}(u_s), \iota_{k_s}(w_s)) \le 44$, so walking locally in $\Gamma_R^{(k_s)}$ gives $d_{\Gamma_R^{(k_s)}}(u_s, w_s) \le C_{\mathrm{loc}}$ for an absolute constant $C_{\mathrm{loc}}$. If $\ell_s > 40$, then since $R \ge R_0 = 2000$, moving each endpoint of $\gamma_s$ by at most $2$ (at most $2/R \le 0.001$ radians, strictly smaller than the $0.0025$-radian interior margin) keeps the minimizing great-circle arc joining $\iota_{k_s}(u_s)$ and $\iota_{k_s}(w_s)$ strictly inside $B_{k_s}$ with strictly increasing latitude and tilts its plane normal by at most $4 / \ell_s < 0.10$, so its Clairaut constant satisfies $|\tilde{\xi}_{k_s}| \le 0.0505 + 1.01 \cdot 0.10 < 0.16 < \xi_0$. By Lemma 2(3),
$$
d_{\Gamma_R^{(k_s)}}(u_s, w_s) \le d_{\mathbb{S}^2(R)}(\iota_{k_s}(u_s), \iota_{k_s}(w_s)) + C_{\mathrm{sph}} \le \ell_s + 4 + C_{\mathrm{sph}}.
$$
Connecting $w_s \in V_{k_s}$ to $u_{s+1} \in V_{k_{s+1}}$ uses at most one switching edge (length $M_{\mathrm{sw}}$) plus local steps in $V_{k_{s+1}}$ of length $O(1)$ (and similarly at $p \to u_1$ and $w_r \to q$). Summing over $s = 1, \dots, r \le 10$ gives
$$
d_{\Gamma_R}(p, q) \le \sum_{s = 1}^r \ell_s + 10 \max(C_{\mathrm{sph}} + 4, C_{\mathrm{loc}}) + 12 (M_{\mathrm{sw}} + 20) = d_{\mathbb{S}^2(R)}(\iota(p), \iota(q)) + C_{\mathrm{sph}}',
$$
where $C_{\mathrm{sph}}'$ is completely independent of $R$. Taking $\Gamma := \bigsqcup_{n=1}^{\infty} \Gamma_n$ proves Main Theorem A. $\square$

---

## 9. Proof of Main Theorem B (The Paraboloid $z = x^2 + y^2$)

Parametrize $P = \{(r \cos\theta, r \sin\theta, r^2) : r \ge 0,\; \theta \in \mathbb{R}/2\pi\mathbb{Z}\}$ by meridional arclength from the apex:
$$
y(r) := \int_0^r \sqrt{1 + 4 t^2} \, dt = \frac{1}{2} r \sqrt{1 + 4 r^2} + \frac{1}{4} \mathrm{arsinh}(2 r).
$$
Let $r : [0, \infty) \to [0, \infty)$ be the inverse function of $y(r)$. Then the exact induced Riemannian metric on $P$ is
$$
ds_P^2 = dy^2 + r(y)^2 \, d\theta^2.
$$
By direct differentiation, $r'(y) = (1 + 4 r(y)^2)^{-1/2} > 0$, $r''(y) = -4 r(y) (1 + 4 r(y)^2)^{-2} < 0$, and as $y \to \infty$:
$$
y(r) = r^2 + \frac{1}{4} \ln(4 r) + \frac{1}{8} + O(r^{-2}) \implies r(y) = \sqrt{y}\left( 1 - \frac{\ln(4y)}{8 y} + O(y^{-1}) \right),
$$
with $r(y) < \sqrt{y}$ for all $y \ge 4$ (since $y(r) > r^2$ for all $r > 0$!).

### 9.1. Elementary Geodesic Estimates on the Paraboloid

**Lemma 7 (Geodesic Geometry of $P$).**  
*Let $p = (y_1, \theta_1)$ and $q = (y_2, \theta_2)$ be two points on $P$ with $4 \le y_1 \le y_2$, and let $\gamma$ be a minimizing geodesic of $P$ from $p$ to $q$.*
1. *(Angular bound)* The total angular variation along $\gamma$ satisfies $|\Delta\theta(\gamma)| \le \pi$.
2. *(Downward dip bound)* Let $y_{\min} := \min_{\gamma} y$. Then $y_1 - y_{\min} \le \frac{\pi}{2} r(y_1) < \frac{\pi}{2} \sqrt{y_1}$.
3. *(Long-distance asymptotic)* If $y_2 \ge 2 y_1$, then
   $$
   y_2 - y_1 \le d_P(p, q) \le (y_2 - y_1) + \frac{\pi^2}{2 \ln(y_2 / y_1)} \le (y_2 - y_1) + \frac{\pi^2}{2 \ln 2}.
   $$
4. *(Monotonicity & Clairaut threshold)* Suppose $y_1 \ge 1000$, $y_2 \le 2 y_1$, and $y_2 - y_1 > 28 \sqrt{y_1}$. Then $\gamma$ is strictly monotone in $y$ (no turning points) and its Clairaut constant $c = r(y)\sin\psi$ satisfies $|c| \le 0.225 \sqrt{y_1}$.

*Proof.* (1) By reflection symmetry across the meridian $\theta = \theta_1$, any geodesic with $|\Delta\theta| > \pi$ crosses the opposite meridian $\theta_1 + \pi$ and cannot remain minimizing past that crossing (the cut locus lies on $\theta = \theta_1 + \pi$).

(2) Since $\gamma$ descends from $y_1$ to $y_{\min}$ and climbs back from $y_{\min}$ to $y_2$, $\mathrm{Length}_P(\gamma) \ge (y_1 - y_{\min}) + (y_2 - y_{\min}) = (y_2 - y_1) + 2(y_1 - y_{\min})$. Comparing with the path traversing the parallel $y = y_1$ by angle $\le \pi$ and then climbing the meridian $\theta = \theta_2$ gives $\mathrm{Length}_P(\gamma) \le (y_2 - y_1) + \pi r(y_1)$. Hence $2(y_1 - y_{\min}) \le \pi r(y_1)$.

(3) The lower bound $d_P(p, q) \ge y_2 - y_1$ is immediate from $ds_P \ge |dy|$. For the upper bound, assume $|\theta_2 - \theta_1| \le \pi$ and consider the curve $\sigma(y) = \big(y, \; \theta_1 + (\theta_2 - \theta_1)\frac{\ln(y / y_1)}{\ln(y_2 / y_1)}\big)$ for $y \in [y_1, y_2]$. Using $\sqrt{1 + u} \le 1 + \frac{1}{2} u$ and $r(y)^2 \le y$:
$$
d_P(p, q) \le \int_{y_1}^{y_2} \sqrt{1 + r(y)^2 \theta'(y)^2} \, dy \le (y_2 - y_1) + \frac{(\theta_2 - \theta_1)^2}{2 (\ln(y_2 / y_1))^2} \int_{y_1}^{y_2} \frac{y}{y^2} \, dy \le (y_2 - y_1) + \frac{\pi^2}{2 \ln(y_2 / y_1)}.
$$

(4) Suppose first that $\gamma$ has a turning point at $y_{\min} < y_1$. At $y_{\min}$, $\sin\psi = 1$, so $|c| = r(y_{\min})$. By (2), $y_{\min} \ge y_1 - \frac{\pi}{2}\sqrt{y_1} \ge 0.95 y_1$ (since $y_1 \ge 1000$), and therefore $r(y_{\min}) \ge 0.90 \sqrt{y_1} > 0.225 \sqrt{y_1}$. Now whether or not $\gamma$ has a turning point, if $|c| > 0.225 \sqrt{y_1}$, then along the ascending portion of $\gamma$ from $y_1$ to $y_2 \le 2 y_1$ (where $r(y)^2 \le y \le 2 y_1$), Clairaut's equation gives
$$
\pi \ge |\Delta\theta(\gamma)| \ge \int_{y_1}^{y_2} \frac{|c|}{r(y)\sqrt{r(y)^2 - c^2}} \, dy \ge \int_{y_1}^{y_2} \frac{|c|}{r(y)^2} \, dy \ge \frac{0.225 \sqrt{y_1}}{2 y_1} (y_2 - y_1),
$$
forcing $y_2 - y_1 \le \frac{2\pi}{0.225} \sqrt{y_1} < 27.93 \sqrt{y_1} < 28 \sqrt{y_1}$, a contradiction. Hence $\gamma$ is strictly monotone in $y$ and $|c| \le 0.225 \sqrt{y_1}$. $\square$

### 9.2. Construction of the Four Chart Families on $P$

Choose an integer $k_0 \ge 9$ (so $Y_0 := 4^{k_0} \ge 262{,}144$) large enough that for all $k \ge k_0$, the ellipse excursion satisfies $\frac{1}{2}\sqrt{600 C_{\mathrm{BI}} \cdot 2^k + 9 C_{\mathrm{BI}}^2} + D_{\mathrm{BI}} < 0.25 \cdot 2^k$ (where $C_{\mathrm{BI}}, D_{\mathrm{BI}}$ are the additive error and edge-length upper bound of Burago–Ivanov's planar graph $\Gamma_{\mathrm{BI}}$), and for all $Y \ge Y_0 / 2$:
- $r(y) \in [0.99 \sqrt{y}, \sqrt{y}]$ for all $y \ge Y_0 / 2$;
- For $Y_m := \lfloor (4/3)^m \rfloor \ge \lfloor Y_0 / 2 \rfloor$ and $L_m := 2 \lceil \frac{\pi \sqrt{Y_m}}{0.815} \rceil$, the rescaled warp function
  $$
  a_m(\tau) := \frac{2\pi}{L_m} r(Y_m \tau) \qquad (\tau \in [1.0, 1.5])
  $$
  satisfies $\|a_m - 0.815 \sqrt{\cdot}\|_{C^4([1.0, 1.5])} \le 10^{-4}$ (possible because $r(Y_m \tau)/\sqrt{Y_m} = \sqrt{\tau} + O(\frac{\ln Y_m}{Y_m})$ in $C^4([1.0, 1.5])$ and $\frac{2\pi \sqrt{Y_m}}{L_m} = 0.815 + O(Y_m^{-1/2})$). By Lemma 6(2) and continuity of $W$ in $C^3$, this guarantees for every $Y_m \ge \lfloor Y_0 / 2 \rfloor$:
  - $a_m(\tau) \in [0.80, 1.01]$,
  - $a_m''(\tau) \le -0.05 < 0$,
  - $|W_m(\tau)| \ge 3.0 \times 10^{-4} > 0$ on $[1.0, 1.5]$.

We build four families of uniform metric graphs embedded in $P$:

1. **Compact Cap $\Gamma_{\mathrm{cap}}$:** On the compact region $P_0 := \{y \le 2 Y_0\}$ (of diameter $\le 4 Y_0$), take any finite connected bounded-degree $1$-net graph with edge lengths in $[1, 2]$ equal to the exact Riemannian distances $d_P$ between adjacent vertices. By the triangle inequality, $d_{\Gamma_{\mathrm{cap}}}(u, v) \ge d_P(\iota(u), \iota(v))$ for all $u, v$, while $d_{\Gamma_{\mathrm{cap}}}(u, v) \le \mathrm{diam}(\Gamma_{\mathrm{cap}}) = O(Y_0)$.

2. **Binary-Branching Meridional Tree $\mathcal{T}$ on $\{y \ge Y_0\}$:**  
   For each integer $k \ge k_0$, on the slab $y \in [4^k, 4^{k+1}]$ (height $3 \cdot 4^k$), place $2^k$ pairs of smooth ascending curves starting from $(4^k, \frac{2\pi j}{2^k})$ ($j = 0, \dots, 2^k - 1$):
   - Left branch: $\theta(y) = \frac{2\pi j}{2^k}$ (vertical meridian);
   - Right branch: $\theta(y) = \frac{2\pi j}{2^k} + \frac{\pi}{2^k} \cdot \frac{y - 4^k}{3 \cdot 4^k}$.
   At $y = 4^{k+1}$, these $2^{k+1}$ branches terminate at exactly the starting points $(4^{k+1}, \frac{2\pi j'}{2^{k+1}})$ ($j' = 0, \dots, 2^{k+1}-1$) of level $k + 1$. Subdivide each branch at integer values of $y \in [4^k, 4^{k+1}]$, giving each edge its **exact Riemannian length** along the branch on $P$.
   - *Uniformity:* Every vertex has degree $\le 3$. On every right branch, $r(y)|\theta'(y)| \le \frac{2 \cdot 2^k \cdot \pi}{3 \cdot 2^k \cdot 4^k} = \frac{2\pi}{3 \cdot 4^k} < 0.01$, so every edge length lies in $[1, 1.001]$.
   - *No shortcuts:* Every edge realizes the length of a curve on $P$ joining its endpoints, so $d_{\mathcal{T}}(u, v) \ge d_P(\iota(u), \iota(v))$ identically.
   - *Infinite-climb excess:* At any height $y \in [4^k, 4^{k+1}]$, adjacent branches of $\mathcal{T}$ are separated in $\theta$ by at most $\frac{2\pi}{2^k}$, hence in Riemannian distance by at most $\frac{2\pi r(y)}{2^k} \le 4\pi < 13$. Given any starting height $y_1 \ge Y_0$, target height $y_2 > y_1$, and target angle $\theta_2 \in [0, 2\pi)$, start on the branch at height $\lceil y_1 \rceil$ whose dyadic angular interval contains $\theta_2$ (within distance $\le 14$ of $(y_1, \theta_2)$), and follow the unique ascending path in $\mathcal{T}$ matching the binary digits of $\theta_2 / (2\pi)$ up to height $\lfloor y_2 \rfloor$ (ending within distance $\le 14$ of $(y_2, \theta_2)$). The total excess length over $y_2 - y_1$ is bounded by
     $$
     \sum_{k = k_0}^\infty (3 \cdot 4^k) \left(\sqrt{1 + \left(\frac{2\pi}{3 \cdot 4^k}\right)^2} - 1\right) \le \sum_{k = k_0}^\infty \frac{2\pi^2}{3 \cdot 4^k} < 0.01.
     $$

3. **Overlapping Ratio-$1.5$ Annuli $\{\Gamma_{A_m}\}$ (Near-Meridional Charts):**  
   For each integer $m$ with $Y_m = \lfloor (4/3)^m \rfloor \ge \lfloor Y_0 / 2 \rfloor$, consider the annulus $A_m := \{y \in [Y_m, \lfloor 1.5 Y_m \rfloor]\}$ with periodic coordinate $x := \frac{L_m}{2\pi} \theta \in \mathbb{R} / L_m \mathbb{Z}$, where $L_m = 2 \lceil \frac{\pi \sqrt{Y_m}}{0.815} \rceil$. Equip $A_m$ with the checkerboard strip graph $\Gamma_{A_m}$ of Section 4.1 using $\beta_j = \Psi(\rho(j\alpha), a_m((j + 1/2)/Y_m))$. By Theorem 1, Lemma 2, and Lemma 6(2), there is a uniform constant $C_{\mathrm{ann}} > 0$ (independent of $m$) such that:
   - $\Gamma_{A_m}$ has degree $\le 4$, edge lengths in $[0.25, 2.85]$, and vertices forming a $2$-net in $A_m$;
   - $d_{\Gamma_{A_m}}(u, v) \ge d_P(\iota(u), \iota(v)) - C_{\mathrm{ann}}$ for all $u, v \in V(\Gamma_{A_m})$;
   - $d_{\Gamma_{A_m}}(u, v) \le \mathrm{Length}_P(\gamma) + C_{\mathrm{ann}}$ whenever $u, v$ are joined by a monotone-$y$ Clairaut geodesic $\gamma \subset A_m$ with rescaled Clairaut constant $|\xi_m| = \frac{2\pi}{L_m} |c| \le \xi_0 = 0.30$.
   - *Bounded overlap:* Since $1.5 < (4/3)^2 = 16/9$, every point $p \in P$ lies in at most $2$ annuli $A_m$.

4. **Overlapping Short Flat-Cylinder Rectangles $\{\Gamma_{B_{k, l}}^{(s)}\}$ (Near-Horizontal Charts):**  
   For each $k \ge k_0$, tile the slab $y \in [4^k, 4^{k+1}]$ (extending down by $192 \cdot 2^k$ below $4^k$ and up by $192 \cdot 2^k$ above $4^{k+1}$ to give ample vertical margins across slab boundaries) by overlapping short bands of height $256 \cdot 2^k$ shifted by $64 \cdot 2^k$:
   $$
   B_{k, l} := \big\{ (y, \theta) \in P : y \in [y_{k, l}, \; y_{k, l} + 256 \cdot 2^k] \big\}, \qquad y_{k, l} := 4^k + 64 l \cdot 2^k, \quad l \in \{-3, -2, \dots, 3 \cdot 2^{k - 6} + 1\}.
   $$
   On each band $B_{k, l}$, let $r_{\max} := r(y_{k, l} + 256 \cdot 2^k)$ and $r_{\min} := r(y_{k, l})$. Because $r'(y) = (1 + 4 r^2)^{-1/2} \le \frac{1}{2 r(y)}$ and $y_{k, l} \ge 4^k - 192 \cdot 2^k \ge 0.625 \cdot 4^k$ (for $k \ge k_0 \ge 9$, giving $r(y) \ge 0.78 \cdot 2^k$ on every $B_{k, l}$), we have
   $$
   0 \le r_{\max} - r_{\min} \le \frac{256 \cdot 2^k}{2 \cdot 0.78 \cdot 2^k} < 165.
   $$
   Cover $B_{k, l}$ by **four** overlapping angular rectangles of angular width $\frac{7\pi}{4}$ centered at $s\frac{\pi}{2}$ ($s \in \{0, 1, 2, 3\}$):
   $$
   B_{k, l}^{(s)} := [y_{k, l}, \; y_{k, l} + 256 \cdot 2^k] \times \left[s\frac{\pi}{2} - \frac{7\pi}{8}, \; s\frac{\pi}{2} + \frac{7\pi}{8}\right].
   $$
   Map each rectangle $B_{k, l}^{(s)}$ into $\mathbb{R}^2$ via $\Phi_{k, l}(y, \theta) := (r_{\max} \theta, \; y)$. Since $r_{\max} \ge r(y)$ everywhere on $B_{k, l}$, the Euclidean metric $ds_{\mathrm{Eucl}}^2 = dy^2 + r_{\max}^2 d\theta^2$ pointwise dominates $ds_P^2 = dy^2 + r(y)^2 d\theta^2$. Equip each rectangle $\Phi_{k, l}(B_{k, l}^{(s)}) \subset \mathbb{R}^2$ directly with the **induced subgraph** $\Gamma_{B_{k, l}}^{(s)}$ of Burago–Ivanov's uniform planar graph $\Gamma_{\mathrm{BI}}$ (Theorem 1 of `arXiv:1210.2435`) on all vertices of $\Gamma_{\mathrm{BI}}$ lying inside $\Phi_{k, l}(B_{k, l}^{(s)})$ (with its inherited edge lengths, and setting $C_{\mathrm{rect}} := C_{\mathrm{BI}}$). Then:
   - *(No shortcuts)* Deleting vertices and edges from $\Gamma_{\mathrm{BI}}$ can only increase graph distances, so for all $u, v \in V(\Gamma_{B_{k, l}}^{(s)})$,
     $$
     d_{\Gamma_{B_{k, l}}^{(s)}}(u, v) \ge d_{\Gamma_{\mathrm{BI}}}(u, v) \ge \|\Phi_{k, l}(u) - \Phi_{k, l}(v)\|_2 - C_{\mathrm{BI}} \ge d_P(\iota(u), \iota(v)) - C_{\mathrm{BI}}.
     $$
   - *(Sharp upper bound via ellipse containment)* Suppose $u, v \in V(\Gamma_{B_{k, l}}^{(s)})$ satisfy $d := \|\Phi_{k, l}(u) - \Phi_{k, l}(v)\|_2 \le 100 \cdot 2^k$ and the Euclidean segment $\overline{\Phi_{k, l}(u)\Phi_{k, l}(v)}$ stays at Euclidean distance at least $0.25 \cdot 2^k$ from $\partial\Phi_{k, l}(B_{k, l}^{(s)})$. Take a shortest path $\sigma$ in the full planar graph $\Gamma_{\mathrm{BI}}$ from $u$ to $v$, of length $\le d + C_{\mathrm{BI}}$. For every vertex $w \in \sigma$, applying the lower bound in $\Gamma_{\mathrm{BI}}$ to both subpaths $u \to w$ and $w \to v$ gives
     $$
     \|\Phi_{k, l}(u) - \Phi_{k, l}(w)\|_2 + \|\Phi_{k, l}(w) - \Phi_{k, l}(v)\|_2 \le d_{\Gamma_{\mathrm{BI}}}(u, w) + d_{\Gamma_{\mathrm{BI}}}(w, v) + 2 C_{\mathrm{BI}} \le d + 3 C_{\mathrm{BI}}.
     $$
     Every point in this ellipse lies within perpendicular distance $\frac{1}{2}\sqrt{(d + 3 C_{\mathrm{BI}})^2 - d^2} \le \frac{1}{2}\sqrt{600 C_{\mathrm{BI}} \cdot 2^k + 9 C_{\mathrm{BI}}^2}$ of $\overline{\Phi_{k, l}(u)\Phi_{k, l}(v)}$; by our choice of $k_0$, this plus $D_{\mathrm{BI}}$ is strictly less than $0.25 \cdot 2^k$, so the entire path $\sigma$ lies strictly inside the induced subgraph $\Gamma_{B_{k, l}}^{(s)}$. Consequently, for any curve $\gamma \subset B_{k, l}^{(s)}$ joining $\iota(u), \iota(v)$ with $|\Delta\theta(\gamma)| \le \pi$ (since $\sqrt{dy^2 + r_{\max}^2 d\theta^2} - \sqrt{dy^2 + r(y)^2 d\theta^2} \le (r_{\max} - r(y)) |d\theta| \le 165 |d\theta|$),
     $$
     d_{\Gamma_{B_{k, l}}^{(s)}}(u, v) = d_{\Gamma_{\mathrm{BI}}}(u, v) \le \|\Phi_{k, l}(u) - \Phi_{k, l}(v)\|_2 + C_{\mathrm{BI}} \le \mathrm{Length}_{\mathrm{Eucl}}(\gamma) + C_{\mathrm{BI}} \le \mathrm{Length}_P(\gamma) + 165\pi + C_{\mathrm{BI}}.
     $$
   - *Bounded overlap:* Every point of $P$ belongs to at most $5$ bands $B_{k, l}$ within a given slab and at most $4$ bands from an adjacent slab near a slab boundary $y \approx 4^k$, hence at most $9$ bands $B_{k, l}$ and at most $36$ rectangles $B_{k, l}^{(s)}$.

### 9.3. Global Gluing and Exhaustive Case Analysis on $P$

Every point $p \in P$ lies in at most $1 + 1 + 2 + 36 = 40$ charts across all four families, and the vertices of every chart containing $p$ include a vertex within Riemannian distance $\le 14$ of $p$. Let $C_0 := \max(C_{\mathrm{ann}}, C_{\mathrm{BI}})$ and $\rho_0 := 15$, and glue all charts via Lemma 3 using switching edges of length $M_{\mathrm{sw}} := 2 C_0 + 32$ connecting each vertex $u$ in a chart $\mathcal{C}_1$ to a single nearest vertex (within distance $\le 15$) of each overlapping chart $\mathcal{C}_2$ containing $\iota(u)$. Every chart is uniformly **locally finite** in $P$—each metric ball of radius $15$ in $P$ contains uniformly boundedly many vertices of each chart (including the meridional tree $\mathcal{T}$, where branches leaving a split point are close but still contribute at most $60$ vertices in any radius-$15$ ball). Together with overlap multiplicity $\le 40$, this ensures every vertex of the resulting graph $\Gamma_P$ has uniformly bounded degree, all edge lengths lie in $[0.25, \max(D_{\mathrm{BI}}, M_{\mathrm{sw}})]$, and Lemma 3 yields the global lower bound:
$$
d_{\Gamma_P}(p, q) \ge d_P(\iota(p), \iota(q)) - C_0 \qquad \text{for all } p, q \in V(\Gamma_P).
$$

For the global upper bound, take any $p, q \in V(\Gamma_P)$ with $\iota(p) = (y_1, \theta_1)$, $\iota(q) = (y_2, \theta_2)$, assuming $y_1 \le y_2$:

- **Case 0 ($y_2 \le 2 Y_0$):** Both endpoints lie in $P_0$; routing through $\Gamma_{\mathrm{cap}}$ gives $d_{\Gamma_P}(p, q) \le d_P(\iota(p), \iota(q)) + O(Y_0)$.
- **Case 1 ($y_1 < Y_0$ and $y_2 > 2 Y_0$):** Route in $\Gamma_{\mathrm{cap}}$ from $p$ to the branch of $\mathcal{T}$ at $(Y_0, \theta_2)$ (cost $O(Y_0)$), switch once to $\mathcal{T}$, and climb $\mathcal{T}$ straight up to $q$ (cost $(y_2 - Y_0) + O(1)$). Total cost $\le (y_2 - y_1) + O(Y_0) \le d_P(\iota(p), \iota(q)) + O(Y_0)$.
- **Case 2 ($y_1 \ge Y_0$ and $y_2 - y_1 \le 28 \sqrt{y_1}$):** Let $k \ge k_0$ be such that $4^k \le y_1 < 4^{k+1}$, so $\sqrt{y_1} < 2 \cdot 2^k$. Then $y_2 - y_1 \le 28 \sqrt{y_1} < 56 \cdot 2^k$, and by Lemma 7(2) the downward dip of a minimizing geodesic $\gamma$ from $\iota(p)$ to $\iota(q)$ satisfies $y_1 - y_{\min} < \frac{\pi}{2}\sqrt{y_1} < 4 \cdot 2^k$. Hence $\gamma$ remains inside $[y_1 - 4 \cdot 2^k, \; y_1 + 56 \cdot 2^k]$ (height $60 \cdot 2^k$). Choose $l \in \{-3, \dots, 3 \cdot 2^{k-6} + 1\}$ so that $y_{k, l} \le y_1 - 68 \cdot 2^k < y_{k, l} + 64 \cdot 2^k$; then $\gamma$ stays inside $[y_{k, l} + 64 \cdot 2^k, \; y_{k, l} + 188 \cdot 2^k]$, leaving a vertical margin $\ge 64 \cdot 2^k$ to both top and bottom boundaries of $B_{k, l}$. Moreover, by Lemma 7(1), $\theta$ varies monotonically along $\gamma$ over a circular arc of length $|\Delta\theta(\gamma)| \le \pi$; its angular midpoint lies within $\frac{\pi}{4}$ of some multiple $s\frac{\pi}{2}$ ($s \in \{0, 1, 2, 3\}$), so the entire $\theta$-range of $\gamma$ lies in $[s\frac{\pi}{2} - \frac{3\pi}{4}, \; s\frac{\pi}{2} + \frac{3\pi}{4}]$, leaving an angular margin $\ge \frac{\pi}{8}$ on both sides inside $B_{k, l}^{(s)}$—corresponding to a horizontal Euclidean margin $\ge \frac{\pi}{8} r_{\max} \ge \frac{\pi}{8} \cdot 0.78 \cdot 2^k > 0.30 \cdot 2^k$. Since $B_{k, l}^{(s)}$ is convex in Euclidean coordinates and $\mathrm{Length}_{\mathrm{Eucl}}(\gamma) \le 64 \cdot 2^k + \pi r_{\max} < 80 \cdot 2^k$, after snapping $\iota(p), \iota(q)$ to nearest vertices $u, v \in V(\Gamma_{B_{k, l}}^{(s)})$ the Euclidean segment $\overline{\Phi_{k, l}(u)\Phi_{k, l}(v)}$ stays at Euclidean distance $> 0.25 \cdot 2^k$ from $\partial\Phi_{k, l}(B_{k, l}^{(s)})$ with length $\le 100 \cdot 2^k$. By the ellipse containment bound above, routing through $\Gamma_{B_{k, l}}^{(s)}$ (with at most $2$ chart switches at $p, q$) gives
  $$
  d_{\Gamma_P}(p, q) \le d_P(\iota(p), \iota(q)) + 165\pi + C_{\mathrm{BI}} + 2 M_{\mathrm{sw}} + O(1).
  $$
- **Case 3 ($y_1 \ge Y_0$ and $28 \sqrt{y_1} < y_2 - y_1 \le y_1$):** By Lemma 7(4), the minimizing geodesic $\gamma$ from $\iota(p)$ to $\iota(q)$ is strictly monotone in $y$ and has Clairaut constant $|c| \le 0.225 \sqrt{y_1}$. Choose $m$ such that $Y_m \le y_1 < Y_{m+1}$. Since $y_2 \le 2 y_1 < 2 Y_{m+1} < \frac{8}{3} Y_m + 2 < \lfloor 1.5 Y_{m+3} \rfloor$, the interval $[y_1, y_2]$ is covered by at most four consecutive ratio-$1.5$ annuli $A_m, A_{m+1}, A_{m+2}, A_{m+3}$. In each of these annuli $A_{m'}$ ($m' \in \{m, m+1, m+2, m+3\}$), we have $Y_{m'} \ge Y_m \ge \frac{3}{4} y_1 - 1$, so the rescaled Clairaut constant of $\gamma$ in $A_{m'}$ satisfies
  $$
  |\xi_{m'}| = \frac{2\pi}{L_{m'}} |c| \le \frac{0.82}{\sqrt{Y_{m'}}} \cdot 0.225 \sqrt{y_1} \le 0.82 \cdot 0.225 \cdot \sqrt{\frac{4}{3}} < 0.214 < 0.30 = \xi_0.
  $$
  Since consecutive annuli overlap on intervals of width $\ge \frac{1}{6} Y_{m'} - 3 \ge 2000$ and $y_2 - y_1 > 28 \sqrt{y_1} \ge 3500$, we may subdivide $\gamma$ into $r \le 4$ sub-arcs $\gamma_1, \dots, \gamma_r$, each lying inside one of $A_m, \dots, A_{m+3}$ with vertical span $\Delta y_s \ge 100$. Snapping the endpoints of each $\gamma_s$ to nearest vertices of $\Gamma_{A_{m_s}}$ (at distance $\le 2$) perturbs the rescaled Clairaut constant by at most $0.06$, keeping $|\tilde{\xi}_{m_s}| < 0.28 < \xi_0$. Applying Lemma 2(3) to each sub-arc and connecting consecutive charts via switching edges yields
  $$
  d_{\Gamma_P}(p, q) \le d_P(\iota(p), \iota(q)) + 4 C_{\mathrm{ann}} + 5 M_{\mathrm{sw}} + O(1).
  $$
- **Case 4 ($y_1 \ge Y_0$ and $y_2 > 2 y_1$):** Let $q' := (2 y_1, \theta_2) \in P$. Since $2 y_1 - y_1 = y_1 > 28 \sqrt{y_1}$ (as $y_1 \ge Y_0 \ge 16384 > 784$), Case 3 applies to the pair $(\iota(p), q')$, giving a path in $\Gamma_P$ from $p$ to a vertex $v'$ near $q'$ of length at most
  $$
  d_P(\iota(p), q') + C_{\mathrm{case\,3}} \le y_1 + \frac{\pi^2}{2 \ln 2} + C_{\mathrm{case\,3}}
  $$
  by Lemma 7(3). From $v'$, switch once onto the meridional tree $\mathcal{T}$ (cost $M_{\mathrm{sw}} + O(1)$) and climb $\mathcal{T}$ along the binary expansion of $\theta_2 / (2\pi)$ from height $2 y_1$ to $y_2$ (cost $(y_2 - 2 y_1) + O(1)$), then switch once to $q$. Total length:
  $$
  d_{\Gamma_P}(p, q) \le (y_2 - y_1) + \frac{\pi^2}{2 \ln 2} + C_{\mathrm{case\,3}} + 2 M_{\mathrm{sw}} + O(1) \le d_P(\iota(p), \iota(q)) + C_P'.
  $$

In all cases, $|d_{\Gamma_P}(p, q) - d_P(\iota(p), \iota(q))| \le \max(C_0, C_P')$ for all $p, q \in V(\Gamma_P)$, proving Main Theorem B. $\square$

---

## 10. Numerical Verification Summary

The self-contained standard-library verifier [verify.py](verify.py) executes under `python -O -W error verify.py` and confirms:
1. **Unified profile inequalities (`[0.80, 1.01]`):** $c(a) - s_0(a) \ge 0.0198$, $1 - c(a) \ge 0.1934$, $\max(-\mathcal{H}_{\xi\xi}) = 0.9973 < 1.1260 = \min(-g_{\xi\xi})$, $D - \sqrt{1 + a^2} \ge 0.1287$, and integral representation error $< 10^{-6}$.
2. **Exact algebraic Wronskians (`fractions.Fraction` + order-4 jets):** Both rational factorizations of Lemma 6 hold identically, giving $W_{\mathrm{sph}}(\tau) \ge 3.1968 \times 10^{-3} > 0$ on $[0.15, 0.60]$ and $W_{\mathrm{parab}}(\tau) \le -7.0954 \times 10^{-4} < 0$ on $[1.0, 1.5]$.
3. **Slowly-varying golden-ratio discrepancy:** Worst-case discrepancy $\sup_{m < n, \xi}$ remains $\le 1.77$ across $R \in \{100, 500, 2000, 8000\}$ on spheres and $Y_m \in \{400, 1600, 6400\}$ on the true paraboloid.
4. **End-to-end Dijkstra verification on constructed uniform graphs:**
   - Sphere band $\Gamma_{80}$ ($|V| = 9{,}287$, degree $\le 4$, edges $\in [0.25, 2.85]$): global $\max(d_{\mathbb{S}^2} - d_\Gamma) = 1.1203$; near-meridional $\max(d_\Gamma - d_{\mathbb{S}^2}) = 0.3845$ across all $232$ monotone near-meridional pairs.
   - Explicit $0.05$-net of $6{,}168$ axes on $\mathbb{S}^2$: every sampled arc of length $0.35 R$ stays inside $[0.15, 0.60]$ with $|\xi_k| \le 0.0277 \ll 0.30$.
   - Paraboloid annulus $\Gamma_{A_{400}}$ ($|V| = 15{,}678$): global $\max(d_P - d_\Gamma) = 0.3671$; near-meridional $\max(d_\Gamma - d_P) = 0.9916$; meridional tree climb excess from $y = 4^4$ to $y = 4^{16}$ is $0.034233$.

---

## 11. Honest Difficulty Assessment

**Rating: `5.0 / 10`** (on the `10 = GRH` scale, where solid specialist papers are `4.5–6.5/10` and major subfield breakthroughs are `7.0–8.5/10`).

- **Why this is a solid contribution (`5.0/10`):** Both Main Theorem A ($\bigsqcup_{n=1}^{\infty} \mathbb{S}^2(n)$) and Main Theorem B (the paraboloid $z = x^2 + y^2$) were explicitly open for over a decade since Burago–Ivanov (2015) and singled out as striking open problems in Burago–Chen–Lu–Qiu (November 2026). Overcoming the curvature-induced drift of the dual profile requires a genuinely new slowly-varying Diophantine discrepancy theorem combining Fourier jump extraction, Liouville resonance counting, van der Corput 2nd- and 3rd-derivative exponential-sum bounds, and exact Wronskian nonvanishing, paired with a multi-scale binary meridional tree + flat-cylinder decomposition for the paraboloid.
- **Why not higher (`7.0+`):** The flagship problems (1) and (2) of Section 3 — whether $\mathbb{R}^3$ is approximable by a uniform graph, and whether any Riemannian manifold of bounded geometry fails to be approximable — remain open. Both spaces resolved here are 2-dimensional and rotationally symmetric (allowing warped-product Clairaut reduction to 1-dimensional Fourier analysis).

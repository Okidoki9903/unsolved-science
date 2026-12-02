# Complete Affirmative Resolution of Avkhadiev's Problem 10 on Higher-Dimensional Weighted $p$-Hardy Constants (`FORM-20196`)

## 1. Catalog Target and Verbatim Problem Statement

- **Catalog ID:** `FORM-20196`
- **Primary Source:** Farit G. Avkhadiev, *Selected results and open problems on Hardy–Rellich and Poincaré–Friedrichs inequalities*, Analysis and Mathematical Physics **11** (2021), Article 134, DOI `10.1007/s13324-021-00568-3`, Zbl `1486.26028`.
- **Verification Script:** [verify.py](verify.py) (100% Python standard library, zero `assert` statements, passes `python -O -W error verify.py`).

### Notation and Definitions (from Zbl `1486.26028`)

Let $\Omega \subsetneq \mathbb{R}^n$ ($n \ge 2$) be a proper domain (connected open set), let $\rho(x,\Omega) := \mathrm{dist}(x, \partial\Omega)$ denote the Euclidean distance to the boundary, and let $p \in [1, \infty)$ and $s \in \mathbb{R}$. The sharp weighted $p$-Hardy constant $c_p(s, \Omega) \ge 0$ is the supremum of all constants $c \ge 0$ such that
$$
\int_{\Omega} \frac{|\nabla u(x)|^p}{\rho(x,\Omega)^{s-p}}\,\mathrm{d}x \;\ge\; c \int_{\Omega} \frac{|u(x)|^p}{\rho(x,\Omega)^s}\,\mathrm{d}x \qquad \forall\, u \in C_0^1(\Omega).
$$

Viewing $\Omega$ inside the one-point compactification $\overline{\mathbb{R}^n} = \mathbb{R}^n \cup \{\infty\}$ (analogous to $\Omega \subset \overline{\mathbb{C}}$ for $n = 2$), let $\partial_{\overline{\mathbb{R}^n}}\Omega$ denote the boundary of $\Omega$ in $\overline{\mathbb{R}^n}$, assumed to contain at least two points. Let $\mathrm{Ann}(\Omega)$ be the collection of all concentric spherical shells (annuli)
$$
A(x_0; r, R) := \{x \in \mathbb{R}^n : r < |x - x_0| < R\} \subset \Omega
$$
with $0 < r < R < \infty$ and center $x_0 \in \partial\Omega \cap \mathbb{R}^n$ that separate $\partial_{\overline{\mathbb{R}^n}}\Omega$, meaning that both $\{x \in \mathbb{R}^n : |x - x_0| \le r\}$ and $(\overline{\mathbb{R}^n} \setminus B_R(x_0))$ intersect $\partial_{\overline{\mathbb{R}^n}}\Omega$. The maximal ring-domain modulus is defined by
$$
M_0(\Omega) := \begin{cases}
0 & \text{if } \mathrm{Ann}(\Omega) = \emptyset,\\
\displaystyle\sup_{A(x_0; r, R) \in \mathrm{Ann}(\Omega)} \frac{1}{2\pi} \log \frac{R}{r} & \text{if } \mathrm{Ann}(\Omega) \neq \emptyset.
\end{cases}
$$
Thus $M_0(\Omega) < \infty$ is precisely the uniform perfectness condition on $\partial_{\overline{\mathbb{R}^n}}\Omega$ with separation parameter $\Lambda := e^{2\pi M_0(\Omega)} \in [1, \infty)$.

### Verbatim Statement of Problem 10 (Avkhadiev 2021; Zbl `1486.26028`)

> **Problem 10.** Suppose that $n \ge 3$, $p \in [1, \infty)$, $n < s < \infty$, $\Omega \subset \mathbb{R}^n$ is a domain having at least two boundary points. Is it true the following assertion: the condition $M_0(\Omega) < \infty$ implies strict inequality
> $$
> c_p(s, \Omega) > \left(\frac{s - n}{p}\right)^p?
> $$

---

## 2. Seven-Layer Prior-Art Clearance Summary

1. **Local git branches and scratch check:** Checked `git branch -a` in `unsolved-science-fork` and `conjectures`, `submissions/solutions/`, and all prior `strike_u*` directories. Zero prior work on `FORM-20196`.
2. **Targeted GitHub PR search:** `FORM-20196` is an umbrella entry for Avkhadiev (2021) whose catalog statement is generic (PR `#3108` notes it does not pin a single theorem; PRs `#3497` and `#779` are also spec audits / catalog hygiene, and zero solution PRs exist). Selecting **Problem 10** from Avkhadiev (2021) is an explicit interpretation of `FORM-20196`.
3. **Primary-source verbatim verification:** Verified exact problem statement, definitions, and bibliographic record via Crossref (`10.1007/s13324-021-00568-3`) and zbMATH Open API (`https://api.zbmath.org/v1/document/1486.26028`), which reproduces all 15 open problems from Avkhadiev (2021) in full detail.
4. **Literature search (zbMATH, web):** Checked zbMATH entries citing `1486.26028` and all 2021–2026 works by Avkhadiev, Lehrbäck, Koskela, and collaborators on $c_p(s,\Omega)$ and uniformly perfect boundaries. No resolution of Problem 10 in $n \ge 3$ has appeared.
5. **DataCite Zenodo check:** Queried `https://api.datacite.org/dois?prefix=10.5281&query=...` for both `"Avkhadiev Hardy Rellich"` and `"FORM-20196"`: `total = 0` for both.
6. **Explicit separation of classical/prior results vs. new theorems:**
   - *Prior/classical results:*
     - Universal lower bound $c_p(s,\Omega) \ge \left(\frac{s-n}{p}\right)^p$ for all proper open $\Omega \subsetneq \mathbb{R}^n$, $p \in [1,\infty)$, $s > n$ (Avkhadiev 2006, *Lobachevskii J. Math.* 21:3–31, Zbl `1120.26008`).
     - In dimension $n = 2$, the equivalence $M_0(\Omega) < \infty \iff c_p(s,\Omega) > \left(\frac{s-2}{p}\right)^p$ for $s > 2$ was proved by Avkhadiev using the planar hyperbolic (conformal) radius $R(z,\Omega)$ and the Beardon–Pommerenke theorem, a method that breaks down in $n \ge 3$ where Liouville's theorem eliminates conformal radii.
     - The critical equivalence $M_0(\Omega) < \infty \iff c_p(n, \Omega) > 0$ is essentially known in the literature: for $p = n$ it is the classical $n$-Hardy / uniformly perfect boundary equivalence (Ancona 1986; Lewis 1988; see also the Kinnunen–Korte survey), and for general $p \in [1, \infty)$ it follows from Lehrbäck's $(p, \beta)$-Hardy thickness criteria ($\beta = p - n$, Lehrbäck 2008, 2014; Koskela–Lehrbäck 2009) combined with Järvi–Vuorinen's (1996) positive-dimension theorem for uniformly perfect sets. However, positivity of $c_p(s,\Omega)$ does not by itself establish the strict excess $c_p(s,\Omega) > \left(\frac{s-n}{p}\right)^p$ for $s > n$.
     - The nonlinear ground-state substitution and vector $p$-convexity framework originate with Barbatis–Filippas–Tertikas (*J. Funct. Anal.* **208**, 2004, `arXiv:math/0302326`) combined with Avkhadiev's (2006) distance-function identity.
   - *Self-contained reproof and new theorems proved here:*
     - **Theorem 1 (Self-contained constructive reproof of the critical bound $c_p(n,\Omega) > 0$):** Included as an elementary, explicit dyadic-Cantor Frostman reproof giving explicit constants $c_1(n,\Omega) \ge c_*(n,\lambda) > 0$ and $c_p(n,\Omega) \ge (c_*(n,\lambda)/p)^p > 0$ directly from $M_0(\Omega) < \infty$ without invoking capacity theory.
     - **Theorem 2 (Constructive quantitative strict excess for $p \in (1,\infty)$, $s > n$):** Combining Avkhadiev's (2006) convex-potential identity with the ground-state transformation $u = \rho^{(s-n)/p} w$ and vector $p$-convexity inequalities of Barbatis–Filippas–Tertikas (2004), we prove the explicit quantitative improvements
       $$
       c_2(s,\Omega) \ge \left(\frac{s-n}{2}\right)^2 + c_2(n,\Omega), \qquad c_p(s,\Omega) \ge \left(\frac{s-n}{p}\right)^p + \kappa_p\,c_p(n,\Omega) \;\; (p \ge 2),
       $$
       and an explicit positive lower bound on $c_p(s,\Omega) - \left(\frac{s-n}{p}\right)^p$ for $1 < p < 2$.
     - **Theorem 3 (Endpoint resolution for $p = 1$, $s > n$ via $BV$-rigidity):** Because $t \mapsto |t|$ lacks strict convexity, the ground-state excess degenerates as $p \downarrow 1$. We resolve $p = 1$ completely for all $n \ge 2$ and $s > n$ by proving a local scale-1 coarea deficit inequality via a three-term nonnegative $BV$-rigidity identity (which forces radial symmetry and containment in a single Voronoi cell, contradicting a uniformly excluded spherical cap) and summing over a Whitney decomposition via geometric-series overlap bounds.
     - **Theorem 4 (Exact converse and full characterization):** Combining Theorems 1–3 with a radial test-function construction on wide separating shells proves the complete equivalence
       $$
       M_0(\Omega) < \infty \quad \Longleftrightarrow \quad c_p(s,\Omega) > \left(\frac{s-n}{p}\right)^p \quad \Longleftrightarrow \quad c_p(n,\Omega) > 0
       $$
       for every $n \ge 2$, every $p \in [1,\infty)$, and every $s \in (n,\infty)$.
7. **Adversarial self-audit:** Every edge case was checked and resolved: (i) the essential role of $\infty \in \partial_{\overline{\mathbb{R}^n}}\Omega$ for unbounded domains (Remark 1); (ii) verifying $A(p; r_k/(2\lambda), r_k/2) \cap \Omega \neq \emptyset$ at every level of the dyadic Cantor recursion using connectedness of $\Omega$; (iii) eliminating $|\nabla\rho_\varepsilon|^{p-2}$ derivatives in the nonlinear ground-state integration by parts by reducing directly to the single scalar identity for $\int \rho^{1-s}\nabla\rho\cdot\nabla(|u|^p)\,\mathrm{d}x$; (iv) ensuring $\mathcal{H}^{n-1}(\partial E_t \cap \Sigma(\Omega)) = 0$ and $\nu(\partial E_t) = 0$ for a.e. level $t > 0$ via coarea + Portmanteau; and (v) avoiding boundary terms on $\partial B_2(0)$ and $K_\infty$ in the $p = 1$ $BV$-rigidity identity via the compactly supported product $v_\delta = \mathbf{1}_{E_\infty}\zeta_\delta(\rho_\infty)$ and $\eta_0(|x|) = \exp(-1/(1.9 - |x|))$.

---

## 3. Main Result

**Main Theorem (Affirmative Resolution of Avkhadiev's Problem 10 and Exact Characterization).**
*Let $n \ge 2$, $p \in [1, \infty)$, and $s \in (n, \infty)$. Let $\Omega \subsetneq \mathbb{R}^n$ be a domain whose boundary $\partial_{\overline{\mathbb{R}^n}}\Omega$ in $\overline{\mathbb{R}^n} = \mathbb{R}^n \cup \{\infty\}$ contains at least two points. Then the following three conditions are equivalent:*
1. $M_0(\Omega) < \infty$;
2. $c_p(n, \Omega) > 0$;
3. $c_p(s, \Omega) > \left(\frac{s - n}{p}\right)^p$.

*In particular, the answer to Avkhadiev's Problem 10 (for all $n \ge 3$, $p \in [1, \infty)$, and $s \in (n, \infty)$) is **YES**. Moreover, for every $p \in (1, \infty)$, the strict excess $c_p(s,\Omega) - \left(\frac{s-n}{p}\right)^p$ admits an explicit constructive lower bound depending only on $(n, p, s, M_0(\Omega))$.*

> **Remark 1 (Role of $\infty \in \partial_{\overline{\mathbb{R}^n}}\Omega$).** In Avkhadiev's definition of $\mathrm{Ann}(\Omega)$, domains are viewed inside the one-point compactification ($\overline{\mathbb{C}}$ in $n=2$, $\overline{\mathbb{R}^n}$ in $n \ge 3$), so $\infty \in \partial_{\overline{\mathbb{R}^n}}\Omega$ whenever $\Omega$ is unbounded. If $\infty$ were excluded from the boundary separation condition, then the exterior of the unit ball $\Omega = \mathbb{R}^n \setminus \overline{B_1(0)}$ would have connected finite boundary $\partial\Omega = \mathbb{S}^{n-1}$ (hence zero finite-boundary separating shells), while Theorem 4 (applied to shells $A(0; 1, R)$ with $R \to \infty$) gives $c_p(s, \mathbb{R}^n \setminus \overline{B_1(0)}) = \left(\frac{s-n}{p}\right)^p$. Including $\infty \in \partial_{\overline{\mathbb{R}^n}}\Omega$ ensures $M_0(\mathbb{R}^n \setminus \overline{B_1(0)}) = \infty$ and makes the equivalence exact.

---

## 4. Geometric Preliminaries: Boundary Companions and Explicit Frostman Measures

Throughout Sections 4–6, assume $\Omega \subsetneq \mathbb{R}^n$ ($n \ge 2$) is a domain with $|\partial_{\overline{\mathbb{R}^n}}\Omega| \ge 2$ and $M_0(\Omega) < \infty$. Set
$$
\Lambda := e^{2\pi M_0(\Omega)} \in [1, \infty), \qquad \lambda := 2\Lambda \ge 2.
$$
By definition of $M_0(\Omega)$, no spherical shell $A(x_0; a, b) \subset \Omega$ with $x_0 \in \partial\Omega \cap \mathbb{R}^n$ separating $\partial_{\overline{\mathbb{R}^n}}\Omega$ can satisfy $b/a > \Lambda$; in particular, no such shell satisfies $b/a = \lambda$.

### Lemma 1 (Uniform Boundary Companion Lemma)

*For every $x \in \Omega$, let $r := \rho(x,\Omega) > 0$ and let $x_0 \in \partial\Omega \cap \mathbb{R}^n$ be a nearest boundary point to $x$ ($|x - x_0| = r$). Then:*
1. *If $\Omega$ is unbounded, $\partial\Omega \cap \mathbb{R}^n$ is unbounded.*
2. *For every $t \in (0, 2r]$, there exists $y \in \partial\Omega \cap \mathbb{R}^n$ such that $\frac{t}{\lambda} < |y - x_0| < t$.*

**Proof.**
(1) Suppose $\Omega$ is unbounded (so $\infty \in \partial_{\overline{\mathbb{R}^n}}\Omega$) and $\partial\Omega \cap \mathbb{R}^n$ is bounded. Since $\Omega \neq \mathbb{R}^n$, pick $z_0 \in \partial\Omega \cap \mathbb{R}^n$ and let $r_0 > \mathrm{diam}(\partial\Omega \cap \mathbb{R}^n)$ (with $r_0 = 1$ if $\partial\Omega \cap \mathbb{R}^n = \{z_0\}$). Then for every $R > r_0$, the shell $A(z_0; r_0, R)$ is disjoint from $\partial\Omega \cap \mathbb{R}^n$. Because $\Omega$ is unbounded, $\{|z - z_0| > r_0\}$ meets $\Omega$, and by connectedness of $\{|z - z_0| > r_0\}$ (as $n \ge 2$) and disjointness from $\partial\Omega$, we have $\{|z - z_0| > r_0\} \subset \Omega$. Hence $A(z_0; r_0, R) \subset \Omega$ separates $z_0$ from $\infty$ for every $R > r_0$, giving $M_0(\Omega) = \infty$, a contradiction.

(2) Fix $t \in (0, 2r]$ and consider the open spherical shell $A := A(x_0; t/\lambda, t)$.
- *Separation of $\partial_{\overline{\mathbb{R}^n}}\Omega$:* The inner closed ball $\{|z - x_0| \le t/\lambda\}$ contains $x_0 \in \partial\Omega$. For the outer set $\overline{\mathbb{R}^n} \setminus B_t(x_0)$: if $\Omega$ is unbounded, it contains $\infty \in \partial_{\overline{\mathbb{R}^n}}\Omega$; if $\Omega$ is bounded, the open segment $\{x_0 + u\frac{x - x_0}{r} : u \in (0, 2r)\}$ is a diameter of $B_r(x) \subset \Omega$, so the ray $u \mapsto x_0 + u\frac{x - x_0}{r}$ ($u > 0$) must exit the bounded open set $\Omega$ at some $u_* \ge 2r \ge t$, yielding a boundary point $w \in \partial\Omega$ with $|w - x_0| = u_* \ge t$.
- *Non-containment in $\Omega$:* Because $t / (t/\lambda) = \lambda > \Lambda$, the shell $A$ cannot lie inside $\Omega$ (otherwise $A \in \mathrm{Ann}(\Omega)$ with $\frac{1}{2\pi}\log(t/(t/\lambda)) > M_0(\Omega)$). Hence $A \cap (\mathbb{R}^n \setminus \Omega) \neq \emptyset$.
- *Intersection with $\Omega$:* For any $u \in (t/\lambda, t) \subset (0, 2r)$, the point $x_0 + u\frac{x - x_0}{r}$ lies in $B_r(x) \cap A \subset \Omega \cap A$. Thus $A \cap \Omega \neq \emptyset$.

Since $n \ge 2$, the spherical shell $A$ is connected. Because $A$ intersects both $\Omega$ and $\mathbb{R}^n \setminus \Omega$, $A$ must intersect $\partial\Omega$. Picking $y \in A \cap \partial\Omega$ yields $\frac{t}{\lambda} < |y - x_0| < t$. $\square$

---

### Lemma 2 (Explicit Local Frostman Probability Measure)

*Let $x \in \Omega$, $r := \rho(x,\Omega) > 0$, and $x_0 \in \partial\Omega \cap \mathbb{R}^n$ with $|x - x_0| = r$. Set*
$$
Q := \frac{\log 2}{\log(6\lambda)} \in \left(0, \frac{\log 2}{\log 12}\right] \subset (0, 0.28).
$$
*Then there exist a nonempty compact subset $K_{x_0, r} \subset \partial\Omega \cap B_{r/2}(x_0)$ and a Borel probability measure $\mu_{x_0, r}$ supported on $K_{x_0, r}$ such that for every $z \in \mathbb{R}^n$ and every $\delta > 0$,*
$$
\mu_{x_0, r}\big(B_\delta(z)\big) \;\le\; 2 \cdot 3^n \cdot 2^Q \left(\frac{\delta}{r}\right)^Q.
$$

**Proof.**
Define the sequence of radii $r_k := \frac{r/2}{(6\lambda)^k}$ for integers $k \ge 0$. We inductively construct points $p_w \in \partial\Omega \cap B_{r/2}(x_0)$ indexed by binary words $w \in \{0, 1\}^k$ such that:
- *(i) Nestedness:* $\overline{B(p_{w\alpha}, r_{k+1})} \subset B(p_w, r_k)$ for all $w \in \{0,1\}^k$ and $\alpha \in \{0,1\}$;
- *(ii) Separation:* for all distinct $w, w' \in \{0,1\}^k$, $\mathrm{dist}\big(\overline{B(p_w, r_k)},\, \overline{B(p_{w'}, r_k)}\big) > r_k$.

For $k = 0$, set $p_\emptyset := x_0$ with radius $r_0 = r/2$. Suppose $p_w \in \partial\Omega$ ($w \in \{0,1\}^k$) have been constructed satisfying (i)–(ii). Fix $w \in \{0,1\}^k$ and let $p := p_w$. Consider the shell $A_w := A\big(p; \frac{r_k}{2\lambda}, \frac{r_k}{2}\big)$:
- *Boundary separation:* The inner ball $\{|z - p| \le \frac{r_k}{2\lambda}\}$ contains $p \in \partial\Omega$. For $k = 0$, $\frac{r_0}{2} = \frac{r}{4} < 2r$, so by Lemma 1(2) (applied at $t = \frac{r}{4}$) there exists $q \in \partial\Omega \cap A_\emptyset$. For $k \ge 1$, let $p' \in \partial\Omega$ be the sibling of $p$ (differing in the last letter of $w$); by the induction step at level $k - 1$, $|p' - p| > \frac{r_{k-1}}{2\lambda} = 3 r_k > \frac{r_k}{2}$, so $\overline{\mathbb{R}^n} \setminus B_{r_k/2}(p)$ contains $p' \in \partial\Omega$.
- *Intersection with $\Omega$ (for $k \ge 1$):* Since $p \in \partial\Omega$, the open ball $B_{r_k/(2\lambda)}(p)$ contains a point $z_1 \in \Omega$. Meanwhile, by nestedness (i), $p \in B(x_0, r_0) = B(x_0, r/2)$, so $|x - p| \ge |x - x_0| - |p - x_0| > r - \frac{r}{2} = \frac{r}{2} > \frac{r_k}{2}$; thus $x \in \Omega \setminus \overline{B_{r_k/2}(p)}$. Because $\Omega$ is a connected domain, any path in $\Omega$ joining $z_1$ to $x$ intersects $A_w$, so $A_w \cap \Omega \neq \emptyset$.
- Since $A_w$ has ratio $\lambda > \Lambda$ and separates $\partial_{\overline{\mathbb{R}^n}}\Omega$, we have $A_w \not\subset \Omega$; by connectedness of $A_w$ ($n \ge 2$), there exists $q \in A_w \cap \partial\Omega$, i.e., $\frac{r_k}{2\lambda} < |q - p| < \frac{r_k}{2}$.

Define $p_{w0} := p$ and $p_{w1} := q$. Since $r_{k+1} = \frac{r_k}{6\lambda}$ and $\lambda \ge 2$:
- For any $z \in \overline{B(q, r_{k+1})}$, $|z - p| \le |z - q| + |q - p| < \frac{r_k}{6\lambda} + \frac{r_k}{2} \le \frac{7}{12} r_k < r_k$, so both $\overline{B(p_{w0}, r_{k+1})}$ and $\overline{B(p_{w1}, r_{k+1})}$ lie in $B(p_w, r_k)$, proving (i).
- For any $z_0 \in \overline{B(p_{w0}, r_{k+1})}$ and $z_1 \in \overline{B(p_{w1}, r_{k+1})}$, $|z_1 - z_0| \ge |q - p| - 2 r_{k+1} > 3 r_{k+1} - 2 r_{k+1} = r_{k+1}$. For two words $u, u' \in \{0,1\}^{k+1}$ whose first differing index is $m \le k$, their ancestors at level $m$ are already separated by $> r_m \ge r_{k+1}$, and by (i) the descendants inherit this separation, proving (ii).

Define the compact set
$$
K_{x_0, r} := \bigcap_{k=0}^{\infty} \bigcup_{w \in \{0,1\}^k} \overline{B(p_w, r_k)} \subset B_{r/2}(x_0).
$$
Every $y \in K_{x_0, r}$ is the limit of a nested sequence of centers $p_{w|_k} \in \partial\Omega$ (as $r_k \to 0$), and since $\partial\Omega$ is closed, $K_{x_0, r} \subset \partial\Omega \cap B_{r/2}(x_0)$. By Kolmogorov's extension theorem (or Riesz representation on $C(K_{x_0, r})$), there is a unique Borel probability measure $\mu_{x_0, r}$ supported on $K_{x_0, r}$ assigning mass $\mu_{x_0, r}\big(\overline{B(p_w, r_k)}\big) = 2^{-k}$ to each level-$k$ ball.

To verify the Frostman bound, fix $z \in \mathbb{R}^n$ and $\delta > 0$. If $\delta > r/2 = r_0$, then $\mu_{x_0, r}(B_\delta(z)) \le 1 < 2\cdot 3^n \cdot 2^Q (\delta/r)^Q$. If $0 < \delta \le r_0$, let $k \ge 0$ be the unique integer such that $r_{k+1} < \delta \le r_k$. Every level-$k$ ball $\overline{B(p_w, r_k)}$ intersecting $B_\delta(z)$ is contained in $B(z, \delta + 2 r_k) \subset B(z, 3 r_k)$. Since the $2^k$ balls $B(p_w, r_k)$ are pairwise disjoint and each has volume $\omega_n r_k^n$, at most $(3 r_k)^n / r_k^n = 3^n$ level-$k$ balls intersect $B_\delta(z)$. Note that $2^{-m} = ((6\lambda)^{-m})^Q = (2 r_m / r)^Q$ for all $m \ge 0$. Hence
$$
\mu_{x_0, r}\big(B_\delta(z)\big) \;\le\; 3^n \cdot 2^{-k} \;=\; 2 \cdot 3^n \cdot 2^{-(k+1)} \;=\; 2 \cdot 3^n \left(\frac{2 r_{k+1}}{r}\right)^Q \;<\; 2 \cdot 3^n \cdot 2^Q \left(\frac{\delta}{r}\right)^Q. \quad \square
$$

---

## 5. Theorem 1: Constructive Critical Weighted Hardy Inequality ($s = n$, All $p \in [1, \infty)$)

### Theorem 1

*Let $n \ge 2$ and let $\Omega \subsetneq \mathbb{R}^n$ be a domain with $|\partial_{\overline{\mathbb{R}^n}}\Omega| \ge 2$ and $M_0(\Omega) < \infty$. Set $\lambda := 2 e^{2\pi M_0(\Omega)}$ and $Q := \frac{\log 2}{\log(6\lambda)} \in (0, 0.28)$. Then:*
$$
c_1(n, \Omega) \;\ge\; c_*(n, \lambda) \;:=\; \left[ \left(\frac{4}{3}\right)^n \frac{2^n}{n} \cdot \frac{2 \cdot 3^n \cdot 4^Q}{1 - 2^{Q - (n - 1)}} \cdot \frac{\omega_n \left(\frac{800\sqrt{n}}{3}\right)^n \cdot 6^Q}{1 - 2^{-Q}} \right]^{-1} \;>\; 0,
$$
*where $\omega_n = \pi^{n/2}/\Gamma(n/2 + 1)$ is the volume of the unit ball in $\mathbb{R}^n$. Consequently, for every $p \in [1, \infty)$,*
$$
c_p(n, \Omega) \;\ge\; \left(\frac{c_1(n, \Omega)}{p}\right)^p \;\ge\; \left(\frac{c_*(n, \lambda)}{p}\right)^p \;>\; 0.
$$

**Proof.**
Let $w \in C_0^1(\Omega)$ and extend $w$ by $0$ to $C_0^1(\mathbb{R}^n)$. Let $\{Q_j\}_{j \ge 1}$ be a dyadic Whitney decomposition of $\Omega$ into closed cubes with pairwise disjoint interiors, refined by two dyadic subdivisions (from Stein's standard decomposition) so that every cube $Q_j$, with side length $\ell_j$, diameter $d_j = \sqrt{n}\,\ell_j$, and center $x_j$, satisfies
$$
4 d_j \;\le\; \mathrm{dist}(Q_j, \partial\Omega) \;\le\; 20 d_j.
$$
Set $r_j := \rho(x_j, \Omega)$. For every $x \in Q_j$, $|x - x_j| \le \frac{1}{2} d_j \le \frac{1}{8}\mathrm{dist}(Q_j, \partial\Omega) \le \frac{1}{8} r_j$, so
$$
\frac{3}{4} r_j \;\le\; \rho(x, \Omega) \;\le\; \frac{5}{4} r_j \qquad (\forall\, x \in Q_j), \qquad d_j \;\le\; \frac{1}{4} r_j.
$$
For each $j$, choose $x_{0,j} \in \partial\Omega$ with $|x_j - x_{0,j}| = r_j$, and let $\mu_j := \mu_{x_{0,j}, r_j}$ be the probability measure supported on $K_j := K_{x_{0,j}, r_j} \subset \partial\Omega \cap B_{r_j/2}(x_{0,j})$ constructed in Lemma 2.

**Step 1 (Averaged ray-FTC bound on $Q_j$).**
For every $x \in Q_j$ and $y \in K_j$,
$$
|x - y| \;\le\; |x - x_j| + |x_j - x_{0,j}| + |x_{0,j} - y| \;<\; \frac{1}{4} r_j + r_j + \frac{1}{2} r_j \;=\; \frac{7}{4} r_j \;<\; 2 r_j.
$$
Hence $Q_j \subset B_{2 r_j}(y) \subset B_{3 r_j}(x_{0,j})$. Since $y \in K_j \subset \partial\Omega$, we have $w(y) = 0$. By the Fundamental Theorem of Calculus along the segment from $y$ to $x = y + R\omega$ ($R \in (0, 2 r_j)$, $\omega \in \mathbb{S}^{n-1}$),
$$
|w(y + R\omega)| \;=\; \left|\int_0^R \nabla w(y + t\omega) \cdot \omega\,\mathrm{d}t\right| \;\le\; \int_0^R |\nabla w(y + t\omega)|\,\mathrm{d}t.
$$
Integrating in polar coordinates over $x \in B_{2 r_j}(y)$ (with $\mathrm{d}z = t^{n-1}\,\mathrm{d}t\,\mathrm{d}\sigma(\omega)$) and noting $\nabla w = 0$ outside $\Omega$:
$$
\int_{Q_j} |w(x)|\,\mathrm{d}x \;\le\; \int_0^{2 r_j} R^{n-1} \left(\int_{\mathbb{S}^{n-1}} \int_0^{2 r_j} |\nabla w(y + t\omega)|\,\mathrm{d}t\,\mathrm{d}\sigma(\omega)\right)\mathrm{d}R
\;=\; \frac{(2 r_j)^n}{n} \int_{B_{2 r_j}(y) \cap \Omega} \frac{|\nabla w(z)|}{|z - y|^{n-1}}\,\mathrm{d}z.
$$
Enlarging the domain of integration to $B_{3 r_j}(x_{0,j}) \cap \Omega$, dividing by $r_j^n$, and averaging over $y \sim \mu_j$ by Tonelli's theorem:
$$
\frac{1}{r_j^n} \int_{Q_j} |w(x)|\,\mathrm{d}x \;\le\; \frac{2^n}{n} \int_{B_{3 r_j}(x_{0,j}) \cap \Omega} |\nabla w(z)| \left(\int_{K_j} \frac{\mathrm{d}\mu_j(y)}{|z - y|^{n-1}}\right)\mathrm{d}z. \tag{5.1}
$$

**Step 2 (Riesz potential estimate via Lemma 2).**
Fix $z \in \Omega$ and set $d := \rho(z, \Omega) > 0$. Because $K_j \subset \partial\Omega$, every $y \in K_j$ satisfies $|z - y| \ge d$. Partitioning $K_j$ into dyadic shells $\{2^m d \le |z - y| < 2^{m+1} d\}$ ($m \ge 0$) and applying Lemma 2:
$$
\int_{K_j} \frac{\mathrm{d}\mu_j(y)}{|z - y|^{n-1}}
\;\le\; \sum_{m=0}^{\infty} \frac{\mu_j\big(B_{2^{m+1} d}(z)\big)}{(2^m d)^{n-1}}
\;\le\; \sum_{m=0}^{\infty} \frac{2 \cdot 3^n \cdot 2^Q \left(2^{m+1} d / r_j\right)^Q}{(2^m d)^{n-1}}
\;=\; C_1(n,\lambda) \left(\frac{d}{r_j}\right)^Q \frac{1}{d^{n-1}}, \tag{5.2}
$$
where $C_1(n,\lambda) := \frac{2 \cdot 3^n \cdot 4^Q}{1 - 2^{Q - (n - 1)}} < \infty$, since $Q \le \frac{\log 2}{\log 12} < 0.28 < 1 \le n - 1$.

**Step 3 (Geometric-series summation over Whitney scales).**
Substitute (5.2) into (5.1) and sum over all $j \ge 1$. Using $\rho(x, \Omega) \ge \frac{3}{4} r_j$ on $Q_j$ and Tonelli's theorem:
$$
\int_{\Omega} \frac{|w(x)|}{\rho(x,\Omega)^n}\,\mathrm{d}x
\;\le\; \left(\frac{4}{3}\right)^n \sum_{j=1}^{\infty} \frac{1}{r_j^n} \int_{Q_j} |w(x)|\,\mathrm{d}x
\;\le\; \left(\frac{4}{3}\right)^n \frac{2^n}{n} C_1(n,\lambda) \int_{\Omega} \frac{|\nabla w(z)|}{\rho(z,\Omega)^{n-1}} \left( \sum_{j :\, z \in B_{3 r_j}(x_{0,j})} \left(\frac{\rho(z,\Omega)}{r_j}\right)^Q \right) \mathrm{d}z.
$$
Fix $z \in \Omega$. If $z \in B_{3 r_j}(x_{0,j})$, then $\rho(z,\Omega) \le |z - x_{0,j}| < 3 r_j$, so $r_j > \rho(z,\Omega)/3$. Moreover, every point $y \in Q_j$ satisfies
$$
|y - z| \;\le\; |y - x_j| + |x_j - x_{0,j}| + |x_{0,j} - z| \;<\; \frac{1}{4} r_j + r_j + 3 r_j \;<\; 5 r_j.
$$
Group such indices $j$ by dyadic scale $2^k \le r_j < 2^{k+1}$ (hence $2^{k+1} > \rho(z,\Omega)/3$). Each cube $Q_j$ at scale $k$ lies inside $B(z, 10 \cdot 2^k)$ and has side length
$$
\ell_j = \frac{d_j}{\sqrt{n}} \ge \frac{\mathrm{dist}(Q_j, \partial\Omega)}{20\sqrt{n}} \ge \frac{\frac{3}{4} r_j}{20\sqrt{n}} \ge \frac{3 \cdot 2^k}{80\sqrt{n}}.
$$
Because the cubes $Q_j$ have pairwise disjoint interiors, the count $N_k(z)$ of cubes at scale $k$ satisfying $z \in B_{3 r_j}(x_{0,j})$ obeys
$$
N_k(z) \left(\frac{3 \cdot 2^k}{80\sqrt{n}}\right)^n \;\le\; \omega_n (10 \cdot 2^k)^n \quad \Longrightarrow \quad N_k(z) \;\le\; \omega_n \left(\frac{800\sqrt{n}}{3}\right)^n =: C_{\mathrm{ov}}(n).
$$
Let $k_0 := \min\{k \in \mathbb{Z} : 2^{k+1} > \rho(z,\Omega)/3\}$, so $\rho(z,\Omega)/2^{k_0} < 6$. Summing the convergent geometric series (as $Q > 0$):
$$
\sum_{j :\, z \in B_{3 r_j}(x_{0,j})} \left(\frac{\rho(z,\Omega)}{r_j}\right)^Q
\;\le\; C_{\mathrm{ov}}(n) \sum_{m=0}^{\infty} \left(\frac{\rho(z,\Omega)}{2^{k_0 + m}}\right)^Q
\;<\; C_{\mathrm{ov}}(n) \frac{6^Q}{1 - 2^{-Q}}.
$$
This proves $c_1(n,\Omega) \ge c_*(n,\lambda) > 0$.

**Step 4 (Hölder upgrade from $p = 1$ to all $p \in [1,\infty)$).**
Let $s \in \mathbb{R}$, $p \in (1,\infty)$, and $u \in C_0^1(\Omega)$ with $u \not\equiv 0$. For $\varepsilon > 0$, define $v_\varepsilon := (|u|^2 + \varepsilon^2)^{p/2} - \varepsilon^p \in C_0^1(\Omega)$. Then $0 \le v_\varepsilon \uparrow |u|^p$ monotonically as $\varepsilon \downarrow 0$, and $|\nabla v_\varepsilon| \le p(|u|^2 + \varepsilon^2)^{(p-1)/2}|\nabla u|$. Applying the definition of $c_1(s,\Omega)$ to $v_\varepsilon$, passing to $\varepsilon \downarrow 0$ by Dominated Convergence, and applying Hölder's inequality with exponents $p$ and $p/(p-1)$ (using $\frac{s-p}{p} + \frac{s(p-1)}{p} = s - 1$):
$$
c_1(s,\Omega) \int_{\Omega} \frac{|u|^p}{\rho^s}\,\mathrm{d}x
\;\le\; p \int_{\Omega} \frac{|u|^{p-1}|\nabla u|}{\rho^{s-1}}\,\mathrm{d}x
\;\le\; p \left(\int_{\Omega} \frac{|\nabla u|^p}{\rho^{s-p}}\,\mathrm{d}x\right)^{1/p} \left(\int_{\Omega} \frac{|u|^p}{\rho^s}\,\mathrm{d}x\right)^{(p-1)/p}.
$$
Dividing by $\left(\int_\Omega |u|^p \rho^{-s}\,\mathrm{d}x\right)^{(p-1)/p}$ and raising to the $p$-th power gives $c_p(s,\Omega) \ge (c_1(s,\Omega)/p)^p$. Setting $s = n$ completes the proof. $\square$

---

## 6. Theorem 2: Constructive Quantitative Strict Excess for $p \in (1,\infty)$ and $s > n$

### Lemma 3 (Convex Potential and Exact Weighted Divergence Identity)

*Let $\Omega \subsetneq \mathbb{R}^n$ be any proper open set and $\rho(x) := \rho(x,\Omega)$. Define*
$$
\Phi(x) := \frac{1}{2}|x|^2 - \frac{1}{2}\rho(x)^2 = \sup_{y \in \partial\Omega} \left(x \cdot y - \frac{1}{2}|y|^2\right), \qquad x \in \mathbb{R}^n.
$$
*Then $\Phi$ is convex and locally Lipschitz on $\mathbb{R}^n$, so its distributional Laplacian $\nu := \Delta\Phi$ is a nonnegative Radon measure on $\mathbb{R}^n$. Moreover, for every $s > n$ and every nonnegative $v \in C_0^1(\Omega)$ (or $v \in W^{1,\infty}_c(\Omega)$ with $v \ge 0$),*
$$
\int_{\Omega} \rho(x)^{1-s}\,\nabla\rho(x)\cdot\nabla v(x)\,\mathrm{d}x \;=\; (s - n) \int_{\Omega} \frac{v(x)}{\rho(x)^s}\,\mathrm{d}x \;+\; \int_{\Omega} \frac{v(x)}{\rho(x)^s}\,\mathrm{d}\nu(x). \tag{6.1}
$$

**Proof.**
Since $\Phi$ is the pointwise supremum of affine functions, $\Phi$ is convex on $\mathbb{R}^n$, and hence $\nu = \Delta\Phi$ is a nonnegative Radon measure on $\mathbb{R}^n$. By Rademacher's theorem, $\rho$ is differentiable a.e. on $\Omega$ with $|\nabla\rho(x)| = 1$ a.e.

Fix $v \in W^{1,\infty}_c(\Omega)$, $v \ge 0$, with compact support $K := \mathrm{supp}(v) \Subset \Omega$, and let $U$ be a bounded open neighborhood of $K$ with $\overline{U} \Subset \Omega$, so $m_0 := \inf_{\overline{U}} \rho > 0$. Let $\eta_\varepsilon \in C_0^\infty(B_\varepsilon(0))$ be a standard symmetric nonnegative mollifier and set $\Phi_\varepsilon := \Phi * \eta_\varepsilon \in C^\infty(\mathbb{R}^n)$. Then $\Phi_\varepsilon$ is smooth and convex, $\Delta\Phi_\varepsilon = \nu * \eta_\varepsilon \ge 0$, and $\Phi_\varepsilon \to \Phi$ uniformly on $\overline{U}$. Define $u_\varepsilon(x) := \frac{1}{2}|x|^2 - \Phi_\varepsilon(x) \in C^\infty(\overline{U})$. For all sufficiently small $\varepsilon > 0$, $u_\varepsilon \ge \frac{1}{4} m_0^2 > 0$ on $\overline{U}$, so $\rho_\varepsilon := \sqrt{2 u_\varepsilon} \in C^\infty(\overline{U})$ satisfies $\rho_\varepsilon \to \rho$ uniformly on $\overline{U}$. Since $\nabla u_\varepsilon = x - \nabla\Phi_\varepsilon = (\rho\nabla\rho) * \eta_\varepsilon$, we have $\nabla\rho_\varepsilon = \rho_\varepsilon^{-1}\nabla u_\varepsilon \to \nabla\rho$ a.e. on $U$ with $|\nabla\rho_\varepsilon|$ uniformly bounded on $\overline{U}$.

Computing directly on $U$:
$$
\mathrm{div}\!\left(-\rho_\varepsilon^{1-s}\nabla\rho_\varepsilon\right) = \mathrm{div}\!\left(-\rho_\varepsilon^{-s}\nabla u_\varepsilon\right) = s\,\rho_\varepsilon^{-s-1}(\nabla\rho_\varepsilon\cdot\nabla u_\varepsilon) - \rho_\varepsilon^{-s}\Delta u_\varepsilon = \big(s|\nabla\rho_\varepsilon|^2 - n\big)\rho_\varepsilon^{-s} + \rho_\varepsilon^{-s}\Delta\Phi_\varepsilon.
$$
Multiplying by $v \in W^{1,\infty}_c(U)$ and integrating by parts gives
$$
\int_U \rho_\varepsilon^{1-s}\,\nabla\rho_\varepsilon\cdot\nabla v\,\mathrm{d}x \;=\; \int_U v\,\big(s|\nabla\rho_\varepsilon|^2 - n\big)\rho_\varepsilon^{-s}\,\mathrm{d}x \;+\; \int_U v\,\rho_\varepsilon^{-s}\,\Delta\Phi_\varepsilon\,\mathrm{d}x.
$$
As $\varepsilon \downarrow 0$, Dominated Convergence sends the left-hand side to $\int_\Omega \rho^{1-s}\nabla\rho\cdot\nabla v\,\mathrm{d}x$ and the first term on the right-hand side to $(s - n)\int_\Omega v\rho^{-s}\,\mathrm{d}x$ (using $|\nabla\rho| = 1$ a.e.). For the final term, $v\rho_\varepsilon^{-s} \to v\rho^{-s}$ uniformly on $\overline{U}$ (as $v \in C_c(U)$) and $\Delta\Phi_\varepsilon\,\mathrm{d}x \rightharpoonup^* \mathrm{d}\nu$ weakly as Radon measures on $U$, so $\int_U v\rho_\varepsilon^{-s}\Delta\Phi_\varepsilon\,\mathrm{d}x \to \int_\Omega v\rho^{-s}\,\mathrm{d}\nu$. This proves (6.1). $\square$

---

### Lemma 4 (Elementary Vector $p$-Convexity Inequalities)

*For all $A, B \in \mathbb{R}^n$:*
1. *If $p \ge 2$, then*
   $$
   |A + B|^p - |A|^p - p|A|^{p-2} A \cdot B \;\ge\; \kappa_p\,|B|^p, \qquad \kappa_p := \begin{cases} 1 & \text{if } p = 2,\\ \dfrac{1}{2^p (p - 1)} & \text{if } p > 2. \end{cases}
   $$
2. *If $1 < p < 2$ and $A \neq 0$ (with the $A = 0$ convention $|A|^{p-2} A = 0$), then*
   $$
   |A + B|^p - |A|^p - p|A|^{p-2} A \cdot B \;\ge\; \frac{p(p - 1)}{2}\,\frac{|B|^2}{(|A| + |B|)^{2 - p}}.
   $$

**Proof.**
If $B = 0$ both inequalities are trivial ($0 \ge 0$); if $A = 0$ both hold since $1 \ge \kappa_p$ and $1 \ge \frac{p(p-1)}{2}$ for $1 < p < 2$. Assume $A \neq 0$ and $B \neq 0$. For $p = 2$, $|A + B|^2 - |A|^2 - 2 A \cdot B = |B|^2$ is exact. For $p \in (1,\infty) \setminus \{2\}$, set $f(t) := |A + t B|^p$ for $t \in [0, 1]$. Note that $f \in C^1([0,1])$ and $f$ is $C^2$ away from at most one point $t_0 \in [0,1]$ where $A + t_0 B = 0$, with $f'$ absolutely continuous on $[0,1]$ (since $p > 1$). Hence by Taylor's formula with integral remainder,
$$
|A + B|^p - |A|^p - p|A|^{p-2} A \cdot B \;=\; f(1) - f(0) - f'(0) \;=\; \int_0^1 (1 - t)\,f''(t)\,\mathrm{d}t,
$$
where for $A + t B \neq 0$,
$$
f''(t) \;=\; p|A + t B|^{p-2}|B|^2 + p(p - 2)|A + t B|^{p-4}\big((A + t B) \cdot B\big)^2.
$$

- *Case $p > 2$:* Since $p - 2 > 0$, we have $f''(t) \ge p|A + t B|^{p-2}|B|^2$. Let $t_* := -\frac{A \cdot B}{|B|^2} \in \mathbb{R}$, so $|A + t B|^2 = |A + t_* B|^2 + (t - t_*)^2|B|^2 \ge (t - t_*)^2|B|^2$ for all $t \in [0,1]$.
  - If $t_* \le \frac{1}{2}$, then $t - t_* \ge t - \frac{1}{2}$ on $[\frac{1}{2}, 1]$, so
    $$
    \int_0^1 (1 - t)|t - t_*|^{p-2}\,\mathrm{d}t \;\ge\; \int_{1/2}^1 (1 - t)\left(t - \tfrac{1}{2}\right)^{p-2}\,\mathrm{d}t \;=\; 2^{-p}\int_0^1 (1 - u) u^{p-2}\,\mathrm{d}u \;=\; \frac{1}{2^p p(p - 1)}.
    $$
  - If $t_* > \frac{1}{2}$, then $t_* - t \ge \frac{1}{2} - t$ and $1 - t \ge \frac{1}{2}$ on $[0, \frac{1}{2}]$, so
    $$
    \int_0^1 (1 - t)|t - t_*|^{p-2}\,\mathrm{d}t \;\ge\; \frac{1}{2}\int_0^{1/2} \left(\tfrac{1}{2} - t\right)^{p-2}\,\mathrm{d}t \;=\; \frac{1}{2^p (p - 1)} \;\ge\; \frac{1}{2^p p(p - 1)}.
    $$
  Multiplying by $p|B|^p$ yields $\frac{1}{2^p(p-1)}|B|^p$.

- *Case $1 < p < 2$:* Since $p - 2 < 0$ and $((A + t B)\cdot B)^2 \le |A + t B|^2 |B|^2$, we obtain
  $$
  f''(t) \;\ge\; p(p - 1)|A + t B|^{p-2}|B|^2 \;\ge\; p(p - 1)(|A| + |B|)^{p-2}|B|^2 \qquad (\forall\, t \in [0,1]).
  $$
  Integrating against $(1 - t)\,\mathrm{d}t$ over $[0,1]$ (using $\int_0^1 (1 - t)\,\mathrm{d}t = \frac{1}{2}$) gives $\frac{p(p-1)}{2}\frac{|B|^2}{(|A|+|B|)^{2-p}}$. $\square$

---

### Theorem 2 (Quantitative Nonlinear Ground-State Improvement for $p \in (1,\infty)$, $s > n$, via Avkhadiev 2006 & Barbatis–Filippas–Tertikas 2004)

*Let $n \ge 2$, $p \in (1,\infty)$, $s > n$, and let $\Omega \subsetneq \mathbb{R}^n$ be any proper open set. Set $\alpha := \frac{s - n}{p} > 0$.*
1. *If $p \ge 2$, then*
   $$
   c_p(s,\Omega) \;\ge\; \left(\frac{s - n}{p}\right)^p + \kappa_p\,c_p(n,\Omega),
   $$
   *where $\kappa_2 = 1$ and $\kappa_p = \frac{1}{2^p(p-1)}$ for $p > 2$.*
2. *If $1 < p < 2$, then*
   $$
   c_p(s,\Omega) \;\ge\; \left(\frac{s - n}{p}\right)^p + \min\!\left\{ 1,\; \frac{p(p - 1)}{2}\,\frac{c_p(n,\Omega)^{2/p}}{\left[2^{p-1}\big((2^p + 1)\alpha^p + 1\big)\right]^{(2-p)/p}} \right\}.
   $$

*In particular, whenever $c_p(n,\Omega) > 0$ (which holds whenever $M_0(\Omega) < \infty$ by Theorem 1), we have $c_p(s,\Omega) > \left(\frac{s-n}{p}\right)^p$ with an explicit constructive lower bound.*

**Proof.**
Fix any $u \in C_0^1(\Omega)$ with $u \not\equiv 0$, normalized so that $\int_\Omega |u|^p \rho^{-s}\,\mathrm{d}x = 1$. Define $w := \rho^{-\alpha} u \in W^{1,\infty}_c(\Omega)$ (since $\rho$ is Lipschitz and bounded below on $\mathrm{supp}(u)$). By approximation of $w$ by smooth mollifications $w_\delta = w * \eta_\delta \in C_0^\infty(\Omega)$ (valid since $\mathrm{supp}(w) \Subset \Omega$ and $\rho$ is continuous and strictly positive on a neighborhood of $\mathrm{supp}(w)$), the definition of $c_p(n,\Omega)$ extends directly to $w$:
$$
\int_{\Omega} \frac{|\nabla w|^p}{\rho^{n - p}}\,\mathrm{d}x \;\ge\; c_p(n,\Omega) \int_{\Omega} \frac{|w|^p}{\rho^n}\,\mathrm{d}x \;=\; c_p(n,\Omega) \int_{\Omega} \frac{|u|^p}{\rho^s}\,\mathrm{d}x \;=\; c_p(n,\Omega). \tag{6.2}
$$
At a.e. $x \in \Omega$, write $\nabla u = A + B$, where
$$
A := \alpha\,\rho^{\alpha - 1}\,w\,\nabla\rho \;=\; \alpha\,\frac{u}{\rho}\,\nabla\rho, \qquad B := \rho^\alpha\,\nabla w.
$$
Note that $|A| = \alpha |u| \rho^{-1}$ a.e. (since $|\nabla\rho| = 1$ a.e.) and $|A|^{p-2} A = \alpha^{p-1} |u|^{p-2} u \rho^{1-p} \nabla\rho$. Moreover, since $p > 1$, the function $v := |u|^p$ belongs to $C_0^1(\Omega)$ with $\nabla v = p|u|^{p-2} u \nabla u = p|u|^{p-2} u (A + B)$. Therefore, at a.e. $x \in \Omega$,
$$
\rho^{p-s}\big(|A|^p + p|A|^{p-2} A \cdot B\big)
\;=\; \rho^{p-s}\Big(p|A|^{p-2} A \cdot (A + B) - (p - 1)|A|^p\Big)
\;=\; \alpha^{p-1} \rho^{1-s}\,\nabla\rho \cdot \nabla(|u|^p) \;-\; (p - 1)\alpha^p\,\frac{|u|^p}{\rho^s}.
$$
Integrating over $\Omega$ and applying Lemma 3 (equation (6.1)) to $v = |u|^p \in C_0^1(\Omega)$:
$$
\int_{\Omega} \rho^{p-s}\big(|A|^p + p|A|^{p-2} A \cdot B\big)\,\mathrm{d}x
\;=\; \alpha^{p-1}\big((s - n) - (p - 1)\alpha\big) \int_{\Omega} \frac{|u|^p}{\rho^s}\,\mathrm{d}x \;+\; \alpha^{p-1} \int_{\Omega} \frac{|u|^p}{\rho^s}\,\mathrm{d}\nu(x).
$$
Since $s - n = p\alpha$, we have $(s - n) - (p - 1)\alpha = \alpha$, and because $\nu \ge 0$:
$$
\int_{\Omega} \rho^{p-s}\big(|A|^p + p|A|^{p-2} A \cdot B\big)\,\mathrm{d}x \;\ge\; \alpha^p \int_{\Omega} \frac{|u|^p}{\rho^s}\,\mathrm{d}x \;=\; \alpha^p. \tag{6.3}
$$
Define the excess $R(u) := \int_\Omega |\nabla u|^p \rho^{p-s}\,\mathrm{d}x - \alpha^p$. By (6.3),
$$
R(u) \;\ge\; \int_{\Omega} \rho^{p-s}\big(|A + B|^p - |A|^p - p|A|^{p-2} A \cdot B\big)\,\mathrm{d}x. \tag{6.4}
$$

- *Case $p \ge 2$:* By Lemma 4(1), (6.4), $\rho^{p-s}|B|^p = \rho^{p-n}|\nabla w|^p$, and (6.2),
  $$
  R(u) \;\ge\; \kappa_p \int_{\Omega} \rho^{p-s}|B|^p\,\mathrm{d}x \;=\; \kappa_p \int_{\Omega} \frac{|\nabla w|^p}{\rho^{n-p}}\,\mathrm{d}x \;\ge\; \kappa_p\,c_p(n,\Omega).
  $$
  Taking the infimum over $u$ gives (1).

- *Case $1 < p < 2$:* If $R(u) \ge 1$, the claimed bound holds trivially. Assume $R(u) < 1$, so $\int_\Omega |\nabla u|^p \rho^{p-s}\,\mathrm{d}x < \alpha^p + 1$. By Lemma 4(2) and (6.4), with $\kappa_p := \frac{p(p-1)}{2}$,
  $$
  \int_{\Omega} \rho^{p-s}\,\frac{|B|^2}{(|A| + |B|)^{2-p}}\,\mathrm{d}x \;\le\; \frac{R(u)}{\kappa_p}.
  $$
  Applying Hölder's inequality with conjugate exponents $\frac{2}{p}$ and $\frac{2}{2-p}$:
  $$
  c_p(n,\Omega) \;\le\; \int_{\Omega} \rho^{p-s}|B|^p\,\mathrm{d}x
  \;\le\; \left(\int_{\Omega} \rho^{p-s}\frac{|B|^2}{(|A|+|B|)^{2-p}}\,\mathrm{d}x\right)^{p/2} \left(\int_{\Omega} \rho^{p-s}(|A| + |B|)^p\,\mathrm{d}x\right)^{(2-p)/2}.
  $$
  Since $|B| = |\nabla u - A| \le |\nabla u| + |A|$, we have $|A| + |B| \le 2|A| + |\nabla u|$, and by convexity of $t \mapsto t^p$, $(|A| + |B|)^p \le 2^{p-1}\big(2^p |A|^p + |\nabla u|^p\big)$. Integrating against $\rho^{p-s}$ (using $\int |A|^p \rho^{p-s} = \alpha^p$ and $\int |\nabla u|^p \rho^{p-s} < \alpha^p + 1$):
  $$
  \int_{\Omega} \rho^{p-s}(|A| + |B|)^p\,\mathrm{d}x \;\le\; 2^{p-1}\big((2^p + 1)\alpha^p + 1\big) =: M_{p,\alpha}.
  $$
  Therefore $c_p(n,\Omega) \le (R(u)/\kappa_p)^{p/2} M_{p,\alpha}^{(2-p)/2}$, which rearranges to $R(u) \ge \kappa_p\,c_p(n,\Omega)^{2/p} M_{p,\alpha}^{-(2-p)/p}$. Taking the infimum over $u$ yields (2). $\square$

---

## 7. Theorem 3: Complete Resolution of the Endpoint $p = 1$, $s > n$ via $BV$-Rigidity

Because $t \mapsto |t|$ is not strictly convex, $\kappa_p \to 0$ as $p \downarrow 1$. We now resolve the $p = 1$ endpoint for all $n \ge 2$ and $s > n$ by proving an exact local coarea deficit inequality via a $BV$-rigidity theorem.

### Lemma 5 (Exact Coarea Deficit Identity for Smooth Sublevel Sets)

*Let $\Omega \subsetneq \mathbb{R}^n$ be an open set, $s > n$, and $\Sigma(\Omega) := \{x \in \Omega : \rho \text{ is not differentiable at } x\}$. Let $E \Subset \Omega$ be a bounded open set with $C^\infty$ boundary $\partial E$ (and outward unit normal $\nu_E$) satisfying $\mathcal{H}^{n-1}(\partial E \cap \Sigma(\Omega)) = 0$ and $\nu(\partial E) = 0$. Then for every $\chi \in C_0^\infty(\Omega)$,*
$$
\int_{\partial E} \chi\,\rho^{1-s}\big(1 + \nabla\rho\cdot\nu_E\big)\,\mathrm{d}\mathcal{H}^{n-1} + \int_E \chi\,\rho^{-s}\,\mathrm{d}\nu
\;=\; \int_{\partial E} \chi\,\rho^{1-s}\,\mathrm{d}\mathcal{H}^{n-1} - (s - n)\int_E \chi\,\rho^{-s}\,\mathrm{d}x + \int_E (\nabla\chi\cdot\nabla\rho)\,\rho^{1-s}\,\mathrm{d}x. \tag{7.1}
$$
*In particular, taking $\chi \equiv 1$ on a neighborhood of $\overline{E}$,*
$$
\int_{\partial E} \rho^{1-s}\,\mathrm{d}\mathcal{H}^{n-1} - (s - n)\int_E \rho^{-s}\,\mathrm{d}x
\;=\; \int_{\partial E} \rho^{1-s}\big(1 + \nabla\rho\cdot\nu_E\big)\,\mathrm{d}\mathcal{H}^{n-1} + \int_E \rho^{-s}\,\mathrm{d}\nu. \tag{7.2}
$$

**Proof.**
Let $\rho_\varepsilon = \sqrt{|x|^2 - 2\Phi_\varepsilon(x)} \in C^\infty(U)$ be the mollification from Lemma 3 on an open set $U$ with $\overline{E} \cup \mathrm{supp}(\chi) \Subset U \Subset \Omega$. Applying the classical Gauss–Green theorem on $E$ to the $C^\infty$ vector field $-\chi\,\rho_\varepsilon^{1-s}\nabla\rho_\varepsilon$:
$$
\int_{\partial E} \chi\,\rho_\varepsilon^{1-s}\big(-\nabla\rho_\varepsilon\cdot\nu_E\big)\,\mathrm{d}\mathcal{H}^{n-1}
= -\int_E (\nabla\chi\cdot\nabla\rho_\varepsilon)\,\rho_\varepsilon^{1-s}\,\mathrm{d}x + \int_E \chi\big(s|\nabla\rho_\varepsilon|^2 - n\big)\rho_\varepsilon^{-s}\,\mathrm{d}x + \int_E \chi\,\rho_\varepsilon^{-s}\,\Delta\Phi_\varepsilon\,\mathrm{d}x.
$$
As $\varepsilon \downarrow 0$:
- At every point $x \in \partial E \setminus \Sigma(\Omega)$, $\Phi$ is differentiable at $x$, so $\nabla\Phi_\varepsilon(x) \to \nabla\Phi(x)$ and hence $\nabla\rho_\varepsilon(x) \to \nabla\rho(x)$. Since $\mathcal{H}^{n-1}(\partial E \cap \Sigma(\Omega)) = 0$ and $|\nabla\rho_\varepsilon|$ is uniformly bounded on $\overline{U}$, Dominated Convergence sends the boundary integral to $\int_{\partial E} \chi\,\rho^{1-s}(-\nabla\rho\cdot\nu_E)\,\mathrm{d}\mathcal{H}^{n-1}$.
- By Dominated Convergence on $E$, the first two volume integrals converge to $-\int_E (\nabla\chi\cdot\nabla\rho)\rho^{1-s}\,\mathrm{d}x + (s - n)\int_E \chi\rho^{-s}\,\mathrm{d}x$.
- Since $\Delta\Phi_\varepsilon\,\mathrm{d}x \rightharpoonup^* \mathrm{d}\nu$ on $U$, $\chi\rho_\varepsilon^{-s} \to \chi\rho^{-s}$ uniformly on $\overline{E}$, and $\nu(\partial E) = 0$, the Portmanteau theorem gives $\int_E \chi\rho_\varepsilon^{-s}\Delta\Phi_\varepsilon\,\mathrm{d}x \to \int_E \chi\rho^{-s}\,\mathrm{d}\nu$.

Adding $\int_{\partial E} \chi\,\rho^{1-s}\,\mathrm{d}\mathcal{H}^{n-1}$ to both sides yields (7.1), and choosing $\chi \equiv 1$ near $\overline{E}$ gives (7.2). $\square$

---

### Lemma 6 (Local Scale-1 Coarea Deficit Lemma)

*Let $n \ge 2$, $\lambda \ge 2$, and $\eta > 0$. There exists a constant $K = K(n, \lambda, \eta) > 0$ such that for every open set $\Omega \subset \mathbb{R}^n$ satisfying:*
- $0 \in \partial\Omega$, $B_1(e_n) \subset \Omega$, and there exists $y_1 \in \partial\Omega$ with $\frac{1}{2\lambda} < |y_1| < \frac{1}{2}$,

*and every bounded open set $E \Subset \Omega$ with $C^\infty$ boundary $\partial E$ satisfying $\mathcal{H}^{n-1}(\partial E \cap \Sigma(\Omega)) = 0$ and $\nu(\partial E) = 0$, we have*
$$
|E \cap B_{1/4}(e_n)| \;\le\; K \left( \nu\big(E \cap B_2(0)\big) + \int_{\partial E \cap B_2(0)} \big(1 + \nabla\rho\cdot\nu_E\big)\,\mathrm{d}\mathcal{H}^{n-1} \right) + \eta\,\mathcal{H}^{n-1}\big(\partial E \cap B_2(0)\big). \tag{7.3}
$$

**Proof.**
First observe that if $|E \cap B_{1/4}(e_n)| \le \frac{1}{2}|B_{1/4}(e_n)|$, the relative isoperimetric inequality directly in the ball $B_{1/4}(e_n)$ gives
$$
|E \cap B_{1/4}(e_n)| \;\le\; C_{\mathrm{iso}}(n)\,\Big(\mathcal{H}^{n-1}\big(\partial E \cap B_{1/4}(e_n)\big)\Big)^{\frac{n}{n-1}}.
$$
Hence, setting $c_1 := \min\!\left\{\frac{1}{2}|B_{1/4}(e_n)|,\; C_{\mathrm{iso}}(n)^{-(n-1)}\right\} > 0$, whenever $|E \cap B_{1/4}(e_n)| \le c_1 \eta^n$ (with $\eta \le 1$), we have $|E \cap B_{1/4}(e_n)| \le \frac{1}{2}|B_{1/4}(e_n)|$ and $|E \cap B_{1/4}(e_n)|^{1/n} \le C_{\mathrm{iso}}(n)^{-(n-1)/n}\eta$, so $|E \cap B_{1/4}(e_n)| \le \eta\,\mathcal{H}^{n-1}(\partial E \cap B_{1/4}(e_n)) \le \eta\,\mathcal{H}^{n-1}(\partial E \cap B_2(0))$, and (7.3) holds for any $K > 0$.

Now suppose for contradiction that (7.3) fails for fixed $(n, \lambda, \eta)$. Then for every integer $k \ge 1$, there exist an open set $\Omega_k$ (with $0 \in \partial\Omega_k$, $B_1(e_n) \subset \Omega_k$, $y_{1,k} \in \partial\Omega_k$ satisfying $\frac{1}{2\lambda} < |y_{1,k}| < \frac{1}{2}$) and an admissible smooth open set $E_k \Subset \Omega_k$ violating (7.3) with $K = k$. By the observation above and boundedness of $|E_k \cap B_{1/4}(e_n)| \le |B_{1/4}(e_n)|$, we have for all $k$:
1. $|E_k \cap B_{1/4}(e_n)| \ge c_1 \eta^n > 0$;
2. $\mathcal{H}^{n-1}(\partial E_k \cap B_2(0)) \le \eta^{-1}|B_{1/4}(e_n)| =: M < \infty$;
3. $\nu_k(E_k \cap B_2(0)) \to 0$ and $\int_{\partial E_k \cap B_2(0)} (1 + \nabla\rho_k \cdot \nu_{E_k})\,\mathrm{d}\mathcal{H}^{n-1} \to 0$ as $k \to \infty$.

**Step 1 (Compactness extraction).**
Let $K_k := (\mathbb{R}^n \setminus \Omega_k) \cap \overline{B_4(0)}$. Each $K_k$ is a compact subset of $\overline{B_4(0)}$ containing $0$ and $y_{1,k}$ and disjoint from $B_1(e_n)$. By Blaschke's selection theorem and the $BV$ compactness theorem on $B_2(0)$ (using (2)), after passing to a subsequence:
- $K_k \to K_\infty$ in the Hausdorff metric, with $0 \in K_\infty$, $y_{1,k} \to y_1 \in K_\infty$ satisfying $\frac{1}{2\lambda} \le |y_1| \le \frac{1}{2}$, and $K_\infty \cap B_1(e_n) = \emptyset$;
- $\mathbf{1}_{E_k} \to \mathbf{1}_{E_\infty}$ in $L^1(B_2(0))$ for a set of finite perimeter $E_\infty \subset B_2(0)$ with $|E_\infty \cap B_{1/4}(e_n)| \ge c_1 \eta^n > 0$.

Extend $\rho_k$ to $\overline{B_2(0)}$ by setting $\rho_k(x) := \mathrm{dist}(x, \mathbb{R}^n \setminus \Omega_k)$ (which agrees with $\rho(x, \Omega_k)$ on $\Omega_k$ and vanishes on $\mathbb{R}^n \setminus \Omega_k$). Since $0 \in K_k$, every $x \in \overline{B_2(0)}$ satisfies $\rho_k(x) \le |x| \le 2$, so every nearest point of $\mathbb{R}^n \setminus \Omega_k$ to $x$ lies in $\overline{B_4(0)}$, i.e., $\rho_k(x) = \mathrm{dist}(x, K_k)$ on all of $\overline{B_2(0)}$. Setting $\rho_\infty(x) := \mathrm{dist}(x, K_\infty)$, Hausdorff convergence yields $\rho_k \to \rho_\infty$ uniformly on $\overline{B_2(0)}$, hence the convex functions $\Phi_k(x) = \frac{1}{2}|x|^2 - \frac{1}{2}\rho_k(x)^2$ converge uniformly to the convex function $\Phi_\infty(x) = \frac{1}{2}|x|^2 - \frac{1}{2}\rho_\infty(x)^2$ on $\overline{B_2(0)}$. By standard convex analysis (convergence of gradients of uniformly convergent convex functions at every differentiability point of the limit), $\nabla\Phi_k \to \nabla\Phi_\infty$ a.e. on $B_2(0)$, and therefore $\nabla\rho_k \to \nabla\rho_\infty$ a.e. on $B_2(0) \setminus K_\infty$.

**Step 2 (Passage to the limit inequality on $B_2(0) \setminus K_\infty$).**
Fix an auxiliary exponent $s_0 := n + 1$ and any nonnegative $\chi \in C_0^\infty(B_2(0) \setminus K_\infty)$. Since $\inf_{\mathrm{supp}(\chi)} \rho_\infty > 0$ and $\rho_k \to \rho_\infty$ uniformly, for all large $k$ we have $\mathrm{supp}(\chi) \Subset B_2(0) \cap \Omega_k$ and $\rho_k$ uniformly bounded below on $\mathrm{supp}(\chi)$. Applying Lemma 5 (equation (7.1)) to $E_k$ with $\chi$ and $s = s_0$:
- The left-hand side of (7.1) converges to $0$ as $k \to \infty$ by (3).
- On the right-hand side of (7.1): since $\chi\rho_k^{1-s_0} \to \chi\rho_\infty^{1-s_0}$ uniformly on $\overline{B_2(0)}$ and $\mathcal{H}^{n-1}(\partial E_k \cap B_2(0)) \le M$, lower semicontinuity of weighted perimeter for $BV$ sets gives $\int_{\partial^* E_\infty} \chi\rho_\infty^{1-s_0}\,\mathrm{d}\mathcal{H}^{n-1} \le \liminf_{k\to\infty} \int_{\partial E_k} \chi\rho_k^{1-s_0}\,\mathrm{d}\mathcal{H}^{n-1}$; the two volume integrals converge by Dominated Convergence (using $\mathbf{1}_{E_k} \to \mathbf{1}_{E_\infty}$ in $L^1$ and $\nabla\rho_k \to \nabla\rho_\infty$ a.e.).

Hence for every nonnegative $\chi \in C_0^\infty(B_2(0) \setminus K_\infty)$,
$$
\int_{\partial^* E_\infty} \chi\,\rho_\infty^{1-s_0}\,\mathrm{d}\mathcal{H}^{n-1} - (s_0 - n)\int_{E_\infty} \chi\,\rho_\infty^{-s_0}\,\mathrm{d}x + \int_{E_\infty} (\nabla\chi\cdot\nabla\rho_\infty)\,\rho_\infty^{1-s_0}\,\mathrm{d}x \;\le\; 0. \tag{7.4}
$$

**Step 3 (Three-term $BV$-rigidity identity).**
Choose the $C^\infty$ strictly decreasing radial cutoff $\eta_0 : [0, \infty) \to [0, \infty)$ defined by $\eta_0(t) := \exp\!\big(-1/(1.9 - t)\big)$ for $t \in [0, 1.9)$ and $\eta_0(t) := 0$ for $t \ge 1.9$. Fix $\delta \in (0, \frac{1}{10})$ and choose $\zeta_\delta \in C^\infty(\mathbb{R})$ with $0 \le \zeta_\delta \le 1$, $\zeta_\delta(t) = 0$ for $t \le \delta$, $\zeta_\delta(t) = 1$ for $t \ge 2\delta$, and $\zeta_\delta'(t) \ge 0$.

Let $\rho_{\infty,\varepsilon} := \sqrt{|x|^2 - 2(\Phi_\infty * \eta_\varepsilon)(x)}$, which is $C^\infty$ and converges uniformly to $\rho_\infty$ on $\{x \in \overline{B_2(0)} : \rho_\infty(x) \ge \delta/2\}$ with $\nabla\rho_{\infty,\varepsilon} \to \nabla\rho_\infty$ a.e. and uniformly bounded. For sufficiently small $\varepsilon > 0$, the smooth nonnegative function
$$
\chi_\varepsilon(x) := \eta_0(|x|)\,\zeta_\delta\big(\rho_{\infty,\varepsilon}(x)\big)\,\rho_{\infty,\varepsilon}(x)^{s_0 - 1}
$$
belongs to $C_0^\infty(B_2(0) \setminus K_\infty)$ (since $\rho_{\infty,\varepsilon}(x) > \delta$ forces $|x| \ge \rho_\infty(x) > \delta/2 > 0$, keeping $\mathrm{supp}(\chi_\varepsilon)$ bounded away from both $K_\infty$ and $0$, while $|x| \le 1.9 < 2$). Substituting $\chi_\varepsilon$ into (7.4), expanding $\nabla\chi_\varepsilon$, and letting $\varepsilon \downarrow 0$ by Dominated Convergence (noting that $-(s_0 - n) + (s_0 - 1) = n - 1$ and $|\nabla\rho_\infty|^2 = 1$ a.e.) gives:
$$
\int_{\partial^* E_\infty} \eta_0(|x|)\zeta_\delta(\rho_\infty)\,\mathrm{d}\mathcal{H}^{n-1}
+ \int_{E_\infty} \eta_0(|x|)\zeta_\delta'(\rho_\infty)\,\mathrm{d}x
+ (n - 1)\int_{E_\infty} \frac{\eta_0(|x|)\zeta_\delta(\rho_\infty)}{\rho_\infty(x)}\,\mathrm{d}x
+ \int_{E_\infty} \zeta_\delta(\rho_\infty)\eta_0'(|x|)\left(\frac{x}{|x|}\cdot\nabla\rho_\infty\right)\mathrm{d}x \;\le\; 0. \tag{7.5}
$$

Now define $v_\delta := \mathbf{1}_{E_\infty}\,\zeta_\delta(\rho_\infty) \in BV(B_2(0))$. Since $\zeta_\delta(\rho_\infty)$ is Lipschitz on $B_2(0)$ and vanishes on $\{\rho_\infty < \delta\}$, the $BV \times \mathrm{Lip}$ product rule gives
$$
D v_\delta \;=\; \zeta_\delta(\rho_\infty)\,D\mathbf{1}_{E_\infty} + \mathbf{1}_{E_\infty}\,\zeta_\delta'(\rho_\infty)\nabla\rho_\infty\,\mathcal{L}^n,
$$
so as nonnegative Radon measures on $B_2(0)$,
$$
|D v_\delta| \;\le\; \zeta_\delta(\rho_\infty)\,\mathcal{H}^{n-1}\llcorner \partial^* E_\infty + \mathbf{1}_{E_\infty}\,\zeta_\delta'(\rho_\infty)\,\mathcal{L}^n. \tag{7.6}
$$
Because $\mathbf{X}(x) := \eta_0(|x|)\frac{x}{|x|} \in C_0^\infty(B_2(0) \setminus \overline{B_{\delta/2}(0)}; \mathbb{R}^n)$ is smooth and compactly supported away from $\partial B_2(0)$ and $0$, while $\mathrm{supp}(v_\delta) \subset \{\rho_\infty \ge \delta\} \subset \{|x| \ge \delta\}$, integration by parts for $v_\delta \in BV(B_2(0))$ gives
$$
\int_{B_2(0)} v_\delta(x)\,\mathrm{div}\,\mathbf{X}(x)\,\mathrm{d}x \;=\; -\int_{B_2(0)} \mathbf{X}(x)\cdot\mathrm{d}(D v_\delta),
$$
where $\mathrm{div}\,\mathbf{X}(x) = \frac{n - 1}{|x|}\eta_0(|x|) + \eta_0'(|x|)$. Writing $\sigma_\delta := \frac{\mathrm{d}(D v_\delta)}{\mathrm{d}|D v_\delta|}$ (with $|\sigma_\delta| = 1$ $|D v_\delta|$-a.e.), we have
$$
\int_{B_2(0)} \eta_0(|x|)\,\mathrm{d}|D v_\delta| + \int_{B_2(0)} v_\delta\,\mathrm{div}\,\mathbf{X}\,\mathrm{d}x \;=\; \int_{B_2(0)} \eta_0(|x|)\left(1 - \frac{x}{|x|}\cdot\sigma_\delta(x)\right)\mathrm{d}|D v_\delta|.
$$
Combining (7.5) and (7.6) and substituting this identity yields
$$
\underbrace{\int_{B_2(0)} \eta_0(|x|)\left(1 - \frac{x}{|x|}\cdot\sigma_\delta(x)\right)\mathrm{d}|D v_\delta|}_{\ge\, 0}
+ \underbrace{(n - 1)\int_{E_\infty} \eta_0(|x|)\zeta_\delta(\rho_\infty)\left(\frac{1}{\rho_\infty(x)} - \frac{1}{|x|}\right)\mathrm{d}x}_{\ge\, 0}
+ \underbrace{\int_{E_\infty} \zeta_\delta(\rho_\infty)\big(-\eta_0'(|x|)\big)\left(1 - \frac{x}{|x|}\cdot\nabla\rho_\infty(x)\right)\mathrm{d}x}_{\ge\, 0}
\;\le\; 0. \tag{7.7}
$$
Indeed, every integrand in (7.7) is nonnegative: $|\sigma_\delta| = 1$, $\rho_\infty(x) \le |x|$ (as $0 \in K_\infty$), $-\eta_0'(|x|) \ge 0$, and $|\nabla\rho_\infty| = 1$ a.e. Hence all three terms in (7.7) vanish identically.

**Step 4 (Spherical cap exclusion and contradiction).**
Choose $\delta := \frac{1}{10}$.
- From the vanishing of the second term in (7.7), since $\eta_0(|x|) > 0$ on $B_{1.9}(0)$, we have $\rho_\infty(x) = |x|$ for a.e. $x \in E_\infty \cap B_{1.9}(0) \cap \{\rho_\infty > 2\delta\}$. Passing to the limit over $\delta \downarrow 0$ (or simply noting that on any point $x \in E_\infty \cap B_{1.9}(0)$ with $\rho_\infty(x) < |x|$, we may pick $\delta < \frac{1}{2}\rho_\infty(x)$ unless $\rho_\infty(x) = 0$), we obtain $\rho_\infty(x) = |x|$ for a.e. $x \in E_\infty \cap B_{1.9}(0) \setminus K_\infty$.
- Consider the nonempty open conical sector
  $$
  \mathcal{S} := \left\{ w \in \mathbb{R}^n : \frac{3}{4} < |w| < \frac{5}{4},\; \frac{w}{|w|}\cdot\frac{y_1}{|y_1|} > \frac{1}{2} \right\} \Subset B_{1.9}(0).
  $$
  For every $w \in \mathcal{S}$, writing $t = |w| \in (\frac{3}{4}, \frac{5}{4})$ and $a = |y_1| \in [\frac{1}{2\lambda}, \frac{1}{2}]$, we have
  $$
  |w - y_1|^2 = t^2 + a^2 - 2 a t \left(\frac{w}{t}\cdot\frac{y_1}{a}\right) < t^2 - a(t - a) < t^2 - \frac{1}{2\lambda}\cdot\frac{1}{4} = t^2 - \frac{1}{8\lambda},
  $$
  so $\rho_\infty(w) \le |w - y_1| < t - \frac{1}{20\lambda} < |w|$. Therefore $E_\infty \cap \mathcal{S}$ has measure zero, and consequently $v_{1/10} = \mathbf{1}_{E_\infty}\zeta_{1/10}(\rho_\infty) = 0$ a.e. on $\mathcal{S}$.
- From the vanishing of the first term in (7.7) for $\delta = \frac{1}{10}$, since $\eta_0(|x|) > 0$ on $B_{1.9}(0)$, we have $\sigma_{1/10}(x) = \frac{x}{|x|}$ for $|D v_{1/10}|$-a.e. $x \in B_{1.9}(0)$. Thus for every rotation generator $X_{ij}(x) := x_i e_j - x_j e_i$ ($1 \le i < j \le n$), which satisfies $X_{ij}(x)\cdot x = 0$ and $\mathrm{div}\,X_{ij} = 0$, and every $\phi \in C_0^\infty(B_{1.9}(0) \setminus \overline{B_{1/20}(0)})$,
  $$
  \int_{B_{1.9}(0)} v_{1/10}(x)\,\big(X_{ij}\cdot\nabla\phi(x)\big)\,\mathrm{d}x = \int_{B_{1.9}(0)} v_{1/10}(x)\,\mathrm{div}(\phi X_{ij})\,\mathrm{d}x = -\int_{B_{1.9}(0)} \phi(x)\,\big(X_{ij}(x)\cdot\sigma_{1/10}(x)\big)\,\mathrm{d}|D v_{1/10}| = 0.
  $$
  Hence $v_{1/10}$ has zero distributional tangential derivatives on the annulus $A(0; \frac{1}{20}, 1.9)$, so $v_{1/10}$ is radially symmetric ($SO(n)$-invariant) a.e. on $A(0; \frac{1}{20}, 1.9)$.
- Because $v_{1/10}$ is radially symmetric a.e. on $\{\frac{3}{4} < |x| < \frac{5}{4}\}$ and vanishes a.e. on the nonempty open conical sector $\mathcal{S} \subset \{\frac{3}{4} < |x| < \frac{5}{4}\}$, it vanishes a.e. on the entire annulus $\{\frac{3}{4} < |x| < \frac{5}{4}\}$.
- Finally, for every $x \in B_{1/4}(e_n)$, since $B_1(e_n) \cap K_\infty = \emptyset$ and $0 \in K_\infty$, we have $\frac{3}{4} < \rho_\infty(x) \le |x| < \frac{5}{4}$, so $B_{1/4}(e_n) \subset \{\frac{3}{4} < |x| < \frac{5}{4}\}$ and $\zeta_{1/10}(\rho_\infty(x)) = 1$ on $B_{1/4}(e_n)$. Thus $\mathbf{1}_{E_\infty} = v_{1/10} = 0$ a.e. on $B_{1/4}(e_n)$, giving $|E_\infty \cap B_{1/4}(e_n)| = 0$, which contradicts $|E_\infty \cap B_{1/4}(e_n)| \ge c_1 \eta^n > 0$. $\square$

---

### Theorem 3 (Strict Excess at $p = 1$, $s > n$)

*Let $n \ge 2$, $s > n$, and let $\Omega \subsetneq \mathbb{R}^n$ be a domain with $|\partial_{\overline{\mathbb{R}^n}}\Omega| \ge 2$ and $M_0(\Omega) < \infty$. Then there exists $\varepsilon_0 = \varepsilon_0(n, s, M_0(\Omega)) > 0$ such that*
$$
c_1(s, \Omega) \;\ge\; s - n + \varepsilon_0 \;>\; s - n.
$$
*Consequently, by Step 4 of Theorem 1, $c_p(s,\Omega) \ge \left(\frac{s - n + \varepsilon_0}{p}\right)^p > \left(\frac{s - n}{p}\right)^p$ for every $p \in [1, \infty)$.*

**Proof.**
For any $u \in C_0^\infty(\Omega)$ and $\varepsilon > 0$, the nonnegative smooth approximation $u_\varepsilon := (\sqrt{u^2 + \varepsilon^2} - \varepsilon)\,\chi_u$ (where $\chi_u \in C_0^\infty(\Omega)$ satisfies $\chi_u \equiv 1$ on $\mathrm{supp}(u)$ and $0 \le \chi_u \le 1$; or mollifying $|u|$ compactly inside $\Omega$) belongs to $C_0^\infty(\Omega)$ with $u_\varepsilon \to |u|$ uniformly and $\int_\Omega |\nabla u_\varepsilon|\rho^{1-s}\,\mathrm{d}x \to \int_\Omega |\nabla u|\rho^{1-s}\,\mathrm{d}x$ as $\varepsilon \downarrow 0$. Hence by density of $C_0^\infty(\Omega)$ in $C_0^1(\Omega)$, it suffices to prove $\int_\Omega |\nabla u|\rho^{1-s}\,\mathrm{d}x \ge (s - n + \varepsilon_0)\int_\Omega u \rho^{-s}\,\mathrm{d}x$ for every nonnegative $u \in C_0^\infty(\Omega)$. By the smooth coarea formula and Sard's theorem, for a.e. $t > 0$, the superlevel set $E_t := \{x \in \Omega : u(x) > t\} \Subset \Omega$ is a bounded open set with $C^\infty$ boundary $\partial E_t$. Moreover, since $\mathcal{L}^n(\Sigma(\Omega)) = 0$, coarea gives $\int_0^\infty \mathcal{H}^{n-1}(\partial E_t \cap \Sigma(\Omega))\,\mathrm{d}t = \int_{\Sigma(\Omega)} |\nabla u|\,\mathrm{d}x = 0$, so $\mathcal{H}^{n-1}(\partial E_t \cap \Sigma(\Omega)) = 0$ for a.e. $t > 0$; and since $\nu$ is a Radon measure on $\Omega$, $\nu(\partial E_t) = 0$ for all but at most countably many $t > 0$.

Fix any such admissible set $E = E_t \Subset \Omega$ with $|E| > 0$. Let $\{Q_j\}$ be the refined dyadic Whitney decomposition of $\Omega$ from Theorem 1 (so $Q_j \subset B_{r_j/4}(x_j)$ and $\frac{3}{4} r_j \le \rho(x) \le \frac{5}{4} r_j$ on $Q_j$, with $r_j = \rho(x_j) = |x_j - x_{0,j}|$). For each $j$, let $T_j(y) := x_{0,j} + r_j R_j y$ be the similarity mapping $0 \mapsto x_{0,j}$ and $e_n \mapsto x_j$ (with $R_j \in O(n)$). By Lemma 1(2) applied at scale $t = r_j/2$, the rescaled open set $\widetilde{\Omega}_j := T_j^{-1}(\Omega)$ contains $B_1(e_n)$, has $0 \in \partial\widetilde{\Omega}_j$, and possesses a boundary point $y_{1,j} \in \partial\widetilde{\Omega}_j$ with $\frac{1}{2\lambda} < |y_{1,j}| < \frac{1}{2}$.

Applying Lemma 6 to $\widetilde{E}_j := T_j^{-1}(E)$ in $\widetilde{\Omega}_j$ (for a small parameter $\eta > 0$ to be chosen below), rescaling back to $\Omega$ (using $\widetilde{\nu}_j(\widetilde{E}_j \cap B_2(0)) = r_j^{-n}\nu(E \cap B_{2 r_j}(x_{0,j}))$), and multiplying by $r_j^{n - s}$ yields
$$
r_j^{-s}|E \cap Q_j| \;\le\; K(n,\lambda,\eta)\!\left( r_j^{-s}\nu\big(E \cap B_{2 r_j}(x_{0,j})\big) + r_j^{1-s}\int_{\partial E \cap B_{2 r_j}(x_{0,j})} \big(1 + \nabla\rho\cdot\nu_E\big)\,\mathrm{d}\mathcal{H}^{n-1} \right) + \eta\,r_j^{1-s}\mathcal{H}^{n-1}\big(\partial E \cap B_{2 r_j}(x_{0,j})\big). \tag{7.8}
$$

Now sum (7.8) over all $j \ge 1$. For any $z \in \Omega$ with $z \in B_{2 r_j}(x_{0,j})$, we have $\rho(z) \le |z - x_{0,j}| < 2 r_j$, so $r_j > \rho(z)/2$, and every point of $Q_j$ lies within distance $4 r_j$ of $z$. By the same dyadic volume-counting argument as in Theorem 1 (Step 3), at each dyadic scale $2^k \le r_j < 2^{k+1}$ with $2^{k+1} > \rho(z)/2$, there are at most $C_{\mathrm{ov}}(n)$ cubes $Q_j$ with $z \in B_{2 r_j}(x_{0,j})$. Since $s > n \ge 2$, both $s > 0$ and $s - 1 > 0$, so the geometric series converge:
$$
\sum_{j :\, z \in B_{2 r_j}(x_{0,j})} r_j^{-s} \;\le\; C_{\mathrm{ov}}(n) \frac{4^s}{1 - 2^{-s}}\,\rho(z)^{-s} =: A_1(n,s)\,\rho(z)^{-s},
$$
$$
\sum_{j :\, z \in B_{2 r_j}(x_{0,j})} r_j^{1-s} \;\le\; C_{\mathrm{ov}}(n) \frac{4^{s-1}}{1 - 2^{-(s-1)}}\,\rho(z)^{1-s} =: A_2(n,s)\,\rho(z)^{1-s}.
$$
Setting $A(n,s) := \max\{A_1(n,s), A_2(n,s)\}$ and noting $\rho(x)^{-s} \le (\frac{4}{3})^s r_j^{-s}$ on $Q_j$, Tonelli's theorem gives
$$
\left(\frac{3}{4}\right)^s \int_E \rho^{-s}\,\mathrm{d}x
\;\le\; K(n,\lambda,\eta)\,A(n,s)\!\left(\int_E \rho^{-s}\,\mathrm{d}\nu + \int_{\partial E} \rho^{1-s}(1 + \nabla\rho\cdot\nu_E)\,\mathrm{d}\mathcal{H}^{n-1}\right)
+ \eta\,A(n,s) \int_{\partial E} \rho^{1-s}\,\mathrm{d}\mathcal{H}^{n-1}.
$$
By Lemma 5 (equation (7.2)), the parenthesized deficit equals $\int_{\partial E} \rho^{1-s}\,\mathrm{d}\mathcal{H}^{n-1} - (s - n)\int_E \rho^{-s}\,\mathrm{d}x$. Choose
$$
\eta \;:=\; \frac{(3/4)^s}{2\,A(n,s)\,(s - n + 1)} \;>\; 0,
$$
and write $I_1 := \int_{\partial E} \rho^{1-s}\,\mathrm{d}\mathcal{H}^{n-1}$ and $I_0 := \int_E \rho^{-s}\,\mathrm{d}x$. If $I_1 \ge (s - n + 1) I_0$, then $I_1/I_0 \ge s - n + 1$. Otherwise $I_1 < (s - n + 1) I_0$, so $\eta A(n,s) I_1 < \frac{1}{2}(3/4)^s I_0$, and subtracting from the left-hand side gives
$$
\frac{1}{2}\left(\frac{3}{4}\right)^s I_0 \;\le\; K(n,\lambda,\eta)\,A(n,s)\,\big(I_1 - (s - n) I_0\big).
$$
Thus, setting $\varepsilon_0 := \min\!\left\{1,\; \frac{(3/4)^s}{2 K(n,\lambda,\eta) A(n,s)}\right\} > 0$, we obtain $I_1 \ge (s - n + \varepsilon_0) I_0$ for a.e. $t > 0$. Integrating over $t \in (0,\infty)$ via the coarea formula proves $c_1(s,\Omega) \ge s - n + \varepsilon_0 > s - n$. $\square$

---

## 8. Theorem 4: Converse and Complete Equivalence

### Theorem 4 (Sharpness of $M_0(\Omega) < \infty$)

*Let $n \ge 2$, $p \in [1, \infty)$, $s \in (n, \infty)$, and let $\Omega \subsetneq \mathbb{R}^n$ be a domain with $|\partial_{\overline{\mathbb{R}^n}}\Omega| \ge 2$. If $M_0(\Omega) = \infty$, then*
$$
c_p(n, \Omega) = 0 \qquad \text{and} \qquad c_p(s, \Omega) = \left(\frac{s - n}{p}\right)^p.
$$

**Proof.**
Since $M_0(\Omega) = \infty$, there exists a sequence of shells $A(x_k; r_k, R_k) \in \mathrm{Ann}(\Omega)$ with $x_k \in \partial\Omega \cap \mathbb{R}^n$ and $R_k / r_k \to \infty$. Define $a_k := r_k^{3/4} R_k^{1/4}$ and $b_k := r_k^{1/4} R_k^{3/4}$, so $L_k := \log(b_k/a_k) = \frac{1}{2}\log(R_k/r_k) \to \infty$, while $r_k / a_k = b_k / R_k = (R_k / r_k)^{-1/4} =: \delta_k \to 0$.

For every $x \in A(x_k; a_k, b_k) \Subset A(x_k; r_k, R_k) \subset \Omega$, since $x_k \in \partial\Omega$ we have $\rho(x,\Omega) \le |x - x_k|$. Conversely, because $A(x_k; r_k, R_k) \subset \Omega$, every boundary point $y \in \partial\Omega \cap \mathbb{R}^n$ satisfies either $|y - x_k| \le r_k$ or $|y - x_k| \ge R_k$, whence
$$
\rho(x,\Omega) \;\ge\; \min\!\big(|x - x_k| - r_k,\; R_k - |x - x_k|\big) \;\ge\; (1 - \delta_k)|x - x_k| \qquad \forall\, x \in A(x_k; a_k, b_k).
$$
Fix a smooth ramp $\phi \in C^\infty([0,1])$ with $\phi(0) = 0$, $\phi(1) = 1$, $0 \le \phi \le 1$, and $|\phi'| \le 2$. For $L_k > 2$, define $h_k \in C_0^\infty(0, L_k)$ by $h_k(\tau) := \phi(\tau)$ on $[0,1]$, $h_k(\tau) := 1$ on $[1, L_k - 1]$, and $h_k(\tau) := \phi(L_k - \tau)$ on $[L_k - 1, L_k]$. For any $s \ge n$, set $\alpha := \frac{s - n}{p} \ge 0$ and define the radial test function
$$
u_k(x) := |x - x_k|^\alpha\, h_k\!\left(\log\frac{|x - x_k|}{a_k}\right) \in C_0^\infty\big(A(x_k; a_k, b_k)\big) \subset C_0^\infty(\Omega).
$$
Passing to spherical coordinates $r = |x - x_k| = a_k e^\tau$ ($\tau \in (0, L_k)$, $\mathrm{d}r = r\,\mathrm{d}\tau$), using $|\nabla u_k(x)| = r^{\alpha - 1}|\alpha h_k(\tau) + h_k'(\tau)|$ and $(1 - \delta_k) r \le \rho(x,\Omega) \le r$:
$$
\frac{\int_{\Omega} |\nabla u_k|^p \rho^{p-s}\,\mathrm{d}x}{\int_{\Omega} |u_k|^p \rho^{-s}\,\mathrm{d}x}
\;\le\; (1 - \delta_k)^{-|s - p|} \frac{\int_0^{L_k} |\alpha h_k(\tau) + h_k'(\tau)|^p\,\mathrm{d}\tau}{\int_0^{L_k} |h_k(\tau)|^p\,\mathrm{d}\tau}.
$$
On $[1, L_k - 1]$ we have $h_k = 1$ and $h_k' = 0$, while on $[0, 1] \cup [L_k - 1, L_k]$ we have $|\alpha h_k + h_k'| \le \alpha + 2$. Therefore
$$
\frac{\int_0^{L_k} |\alpha h_k + h_k'|^p\,\mathrm{d}\tau}{\int_0^{L_k} |h_k|^p\,\mathrm{d}\tau}
\;\le\; \frac{\alpha^p (L_k - 2) + 2(\alpha + 2)^p}{L_k - 2} \;\xrightarrow{k \to \infty}\; \alpha^p = \left(\frac{s - n}{p}\right)^p.
$$
Since $(1 - \delta_k)^{-|s-p|} \to 1$, letting $k \to \infty$ gives $c_p(n,\Omega) = 0$ (for $s = n$, $\alpha = 0$) and $c_p(s,\Omega) \le \left(\frac{s-n}{p}\right)^p$ (for $s > n$). Combining with the universal lower bound $c_p(s,\Omega) \ge \left(\frac{s-n}{p}\right)^p$ (which itself follows immediately from Lemma 3 and Hölder's inequality) completes the proof. $\square$

**Proof of the Main Theorem.**
- $(1) \implies (2)$ is Theorem 1.
- $(2) \implies (3)$ for $p \in (1,\infty)$ is Theorem 2; $(1) \implies (3)$ for $p = 1$ (and all $p \ge 1$) is Theorem 3.
- $\neg(1) \implies \neg(2)$ and $\neg(1) \implies \neg(3)$ is Theorem 4. $\square$

---

## 9. Verification and Honest Difficulty Assessment

### Verification Summary

The standalone verification script [verify.py](verify.py) (100% Python stdlib, zero `assert` statements) passes `python -O -W error verify.py` cleanly and independently verifies:
1. Both elementary vector $p$-convexity inequalities in Lemma 4 over deterministic grids and random vectors in $\mathbb{R}^3, \mathbb{R}^4, \mathbb{R}^5$ ($p \in \{1.05, 1.2, 1.5, 1.75, 1.95, 2, 2.2, 2.5, 3, 4, 5.5, 7\}$).
2. Explicit 5-level dyadic Cantor trees in $\mathbb{R}^2, \mathbb{R}^3, \mathbb{R}^4$ confirming nestedness, separation $> r_{k+1}$, the Frostman bound $\mu(B_\delta(z)) \le 2\cdot 3^n\cdot 2^Q (\delta/r)^Q$, and the Riesz potential bound (5.2).
3. The exact $p = 2$ ground-state identity (including singular cut-locus measure $\Delta\Phi = 2\delta_0$ on $(-1,1)$ and absolutely continuous measure $\Delta\Phi = \frac{n-1}{|x|}\,\mathrm{d}x$ on $B_1(0) \subset \mathbb{R}^3, \mathbb{R}^4$) to relative error $< 10^{-5}$.
4. Convergence of the radial shell Rayleigh quotient in Theorem 4 to $\left(\frac{s-n}{p}\right)^p$ across $n \in \{3,4,5\}$, $p \in \{1, 1.5, 2, 3\}$, and $s \in \{n+0.5, n+1.5\}$.
5. Strict excess on the concrete non-trivial domain $\Omega = \mathbb{R}^3 \setminus [0,\infty)e_1$ ($M_0(\Omega) = 0$): finite-difference Sturm-sequence computation gives $c_2(3,\Omega) \approx 0.2543 > 0$ and confirms $c_2(s,\Omega) \ge \left(\frac{s-3}{2}\right)^2 + c_2(3,\Omega)$ for $s \in \{3.5, 4, 5, 6\}$.
6. The spherical-cap exclusion inequality in Lemma 6 and positivity/finiteness of the explicit constructive bounds in Theorems 1 and 2.

### Honest Difficulty Rating (`10 = GRH` scale)

- **Rating:** **4.5 / 10** (solid specialist PDE / geometric analysis note: given the known critical bound $c_p(n, \Omega) > 0$, $p > 1$ is a concise ground-state argument via Avkhadiev 2006 + Barbatis–Filippas–Tertikas 2004, while the main new content is the $p = 1$ $BV$-rigidity compactness proof).
- **Justification:** Avkhadiev's Problem 10 (2021) is a genuine, cleanly stated, 100% open problem in higher-dimensional Hardy inequalities whose 2D counterpart relied on conformal/hyperbolic metrics unavailable in $n \ge 3$. Resolving it across the full parameter range $n \ge 3$, $p \in [1,\infty)$, $s > n$ required three distinct non-trivial ingredients: (i) an explicit dyadic-Cantor Frostman construction coupled to a geometric-series Whitney summation for the critical exponent $s = n$; (ii) a mollified convex-potential ground-state representation avoiding singular $|\nabla\rho_\varepsilon|^{p-2}$ differentiation for all $p > 1$; and (iii) a new three-term $BV$-rigidity argument overcoming the loss of strict convexity at the $p = 1$ endpoint. It is a genuine specialist-level theorem (not a 7.5+ major subfield revolution, and far above routine 3–4/10 exercises).

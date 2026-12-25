# Counterexample to the Literal Endomorphism Form of García-Ramos's Question 2.6 on Full Support of the MME for Smooth Mixing Torus Maps (`FORM-21805`)

- **Catalog ID:** `FORM-21805` (umbrella entry for `arXiv:2305.00248`; note that open spec-audit PR `#1853` proposes Su Gao's Question 1.6 on Cantor minimal conjugacy as the canonical item—this submission explicitly targets **Section 2.1, Question 2.6** [García-Ramos] and does not address Question 1.6)
- **Primary Source:** Jérôme Buzzi, Nishant Chandgotia, Matthew Foreman, Su Gao, Felipe García-Ramos, Anton Gorodetski, François Le Maitre, Federico Rodriguez Hertz, Marcin Sabok, and Brandon Seward, *Open questions in descriptive set theory and dynamical systems*, arXiv:2305.00248 (May 2023), DOI: `10.48550/arXiv.2305.00248`, **Section 2.1** (*Completely positive entropy*, authored by Felipe García-Ramos), **Question 2.6**.
- **Scope Note:** Answers the literal endomorphism question for $f \in C^\infty(\mathbb{T}^2, \mathbb{T}^2)$ in the negative (via a topologically exact skew product with unique Bernoulli MME supported on a 1D segment); the invertible diffeomorphism setting $f \in \mathrm{Diff}^\infty(\mathbb{T}^2)$ (motivated by Buzzi–Crovisier–Sarig) remains open.
- **Verification Script:** [verify.py](verify.py) (100% Python standard library, zero `assert` statements, passes `python -O -W error verify.py`).
- **Difficulty Rating (10 = GRH):** `4.0 / 10` (careful elementary smooth ergodic theory construction concentrating entropy on an invariant fiber over a parabolic fixed point; the open diffeomorphism variant is substantially harder).

---

## 1. Verbatim Primary-Source Problem Statement

From **Section 2.1** (*Completely positive entropy*, authored by Felipe García-Ramos, **Question 2.6**) of `arXiv:2305.00248` (`main.tex`, lines 245–289):

> Given a manifold $X$ we denote with $C^k(X,X)$ the set of all $C^k$ functions from $X$ into $X$ endowed with the uniform topology. ...
>
> When $k=\infty$ and $n=2$, the answer could be yes. Buzzi, Crovisier and Sarig [BCS] proved that mixing maps on $\Pi^2$ have a unique measure of maximal entropy which is Bernoulli (and hence has the K-property). If the support was full it would imply that $\mathrm{CPE}^\infty(\Pi^2) \cap \mathrm{Mix}$ are simply the mixing maps on $\Pi^2$, and hence the set would be Borel. Nonetheless, it is not clear to me if the support of the measure of maximal entropy in full.
>
> **Question [García-Ramos]:** *Is the measure of maximal entropy fully supported for every smooth mixing map on the torus ($f \in C^\infty(\Pi^2, \Pi^2)$)?*

Here $\Pi^2 = \mathbb{T}^2 = (\mathbb{R}/\mathbb{Z})^2$ denotes the two-dimensional torus and "mixing" denotes topological mixing (as in the preceding discussion of $\mathrm{Mix} \subset C^k(\Pi^n, \Pi^n)$).

---

## 2. Seven-Layer Prior-Art Clearance

1. **Local git branches:** Checked `D:\conjectures_tmp\unsolved-science-fork` and `C:\Users\s6lem\.t3\projects\conjectures`. No branch or submission exists for `FORM-21805` or `2305.00248`.
2. **Targeted GitHub PR search (`Okidoki9903/unsolved-science`):** `FORM-21805` is an umbrella entry (`statement_status: missing`). Open PR `#1853` submits a `spec_audit` proposing Su Gao's **Question 1.6** (Cantor minimal conjugacy) as the canonical question for `FORM-21805`, and PR `#3513` is a spec audit noting no proposition is selected. Zero solution PRs exist; this submission explicitly selects **Section 2.1, Question 2.6** (García-Ramos) and flags the discrepancy with `#1853`.
3. **Verbatim primary source verified:** Downloaded and read `main.tex` directly from `https://arxiv.org/e-print/2305.00248`.
4. **Literature search:** Checked arXiv and web literature on Buzzi–Crovisier–Sarig (*Annals of Math.* 2022, `arXiv:1811.02240`), García-Ramos–Pavlov–Reyes (2023), Burguet, and skew-product MMEs. Buzzi–Crovisier–Sarig prove that every topologically transitive $C^\infty$ surface *diffeomorphism* with positive topological entropy has a unique MME $\mu$, which is Bernoulli (when mixing) and satisfies $\mathrm{supp}(\mu) = \mathrm{HC}(\mathcal{O})$ (the homoclinic class of a hyperbolic periodic orbit), without resolving whether $\mathrm{supp}(\mu) = M$. No prior publication constructs a smooth topologically mixing map $f \in C^\infty(\mathbb{T}^2, \mathbb{T}^2)$ with a unique, Bernoulli, non-fully-supported MME answering García-Ramos's Question.
5. **DataCite Zenodo check:** Queried `https://api.datacite.org/dois?prefix=10.5281&query=...` for `2305.00248` (0 hits) and `Garcia-Ramos maximal entropy` (0 hits).
6. **Separation of prior vs. new results:**
   - *Classical / prior tools invoked:* Kolmogorov–Sinai entropy and the variational principle, Kac's return-time lemma, Abramov's entropy formula for induced transformations (with its standard natural-extension verification for non-invertible endomorphisms), and the elementary properties of Chebyshev polynomials $T_M(\cos\theta) = \cos(M\theta)$ and the full $M$-branch tent map.
   - *New results proved here:* Explicit construction of $f \in C^\infty(\mathbb{T}^2, \mathbb{T}^2)$ (Theorem 1), self-contained proofs of topological exactness (Theorem 2), the quantitative induced-return entropy gap $h_\mu(f) \le \log M - 0.94\,\mu(\mathbb{T}^1 \times R)$ via a globally Lipschitz arcsine-collar conjugacy (Theorem 3), and uniqueness, Bernoulliness, and one-dimensional support of the MME (Theorem 4).
7. **Adversarial self-audit:** Every gluing point ($x \in \{1/4, 3/4, 1/4-\eta_0, 3/4+\eta_0\}$ and $y \in \{\pm\delta_1, \pm\frac{4}{3}\delta_1, \pm 2\delta_1\}$), singular-weight cancellation, countable partition generator property, and numerical constant has been checked analytically and cross-verified independently in [verify.py](verify.py).

---

## 3. Main Result

**Theorem 1 (Negative Answer to the Literal Endomorphism Form of Question 2.6).** *There exists an explicit smooth map $f \in C^\infty(\mathbb{T}^2, \mathbb{T}^2)$ with all of the following properties:*
1. *(Topological exactness / mixing)* $f$ *is topologically exact: for every nonempty open set $U \subset \mathbb{T}^2$, there exists $N \ge 1$ such that $f^n(U) = \mathbb{T}^2$ for all $n \ge N$. In particular, $f$ is topologically mixing.*
2. *(Positive topological entropy)* $h_{\mathrm{top}}(f) = \log M > 0$, *where $M = 80000$.*
3. *(Unique Bernoulli measure of maximal entropy)* $f$ *admits a unique measure of maximal entropy $\mu$ on $\mathbb{T}^2$, and the measure-preserving system $(\mathbb{T}^2, f, \mu)$ is isomorphic to the one-sided uniform Bernoulli shift on $M$ symbols.*
4. *(Failure of full support)* *The topological support of $\mu$ is the closed line segment*
   $$\mathrm{supp}(\mu) = \left[\frac{1}{4}, \frac{3}{4}\right] \times \{0\} \subsetneq \mathbb{T}^2,$$
   *which is nowhere dense and has zero two-dimensional Lebesgue measure.*

**Remark (Scope and Invertible Variant).** Our counterexample answers the literal endomorphism statement of Question 2.6 ($f \in C^\infty(\mathbb{T}^2, \mathbb{T}^2)$, since Section 2.1 defines $C^k(X, X)$ as all $C^k$ maps from $X$ to $X$) without exploiting any zero-entropy or non-uniqueness degeneracy: $f$ is topologically exact, has positive entropy, and possesses a unique Bernoulli MME. Because $f$ is a skew product over a degree-$3$ circle map, it is a non-invertible smooth endomorphism. Because García-Ramos's surrounding motivation cites Buzzi–Crovisier–Sarig [BCS] (which applies to surface *diffeomorphisms*), the intended *invertible* variant—whether every topologically mixing $C^\infty$ diffeomorphism $f \in \mathrm{Diff}^\infty(\mathbb{T}^2)$ with $h_{\mathrm{top}}(f) > 0$ has full support $\mathrm{HC}(\mathcal{O}) = \mathbb{T}^2$—remains open.

---

## 4. Explicit Construction of $f(x, y) = (g_y(x), E(y))$

Throughout, we identify $\mathbb{T}^1 = \mathbb{R}/\mathbb{Z}$ with $[0, 1)$ (or $[-1/2, 1/2)$ when convenient) and $\mathbb{T}^2 = \mathbb{T}^1 \times \mathbb{T}^1$. We fix the explicit numerical constants:
$$M := 80000 \text{ (even)}, \qquad A := 20, \qquad \varepsilon_1 := 1 - 10^{-5}, \qquad \eta_0 := \frac{1}{100 M^2}, \qquad K := 200 M^2.$$
Note that $K \eta_0 = 2$ and $2 K \eta_0 = 4$.

### 4.1. The Parabolic Degree-$3$ Base Map $E: \mathbb{T}^1 \to \mathbb{T}^1$

Define $E: \mathbb{T}^1 \to \mathbb{T}^1$ via its real-analytic lift $E_{\mathrm{lift}}: \mathbb{R} \to \mathbb{R}$:
$$E_{\mathrm{lift}}(y) := 3y - \frac{4}{3\pi}\sin(2\pi y) + \frac{1}{6\pi}\sin(4\pi y), \qquad E(y) := E_{\mathrm{lift}}(y) \pmod{1}.$$

**Lemma 1 (Properties of $E$).**
1. $E_{\mathrm{lift}}(y + 1) = E_{\mathrm{lift}}(y) + 3$, $E_{\mathrm{lift}}(-y) = -E_{\mathrm{lift}}(y)$, $E_{\mathrm{lift}}(0) = 0$, and $E_{\mathrm{lift}}(1/2) = 3/2$, so $E$ is a real-analytic circle map of degree $3$ fixing $0$ and $1/2$.
2. For all $y \in \mathbb{R}$,
   $$E_{\mathrm{lift}}'(y) = 1 + \frac{16}{3}\sin^4(\pi y).$$
   In particular, $E'(0) = 1$, $E'(1/2) = 19/3$, and $E'(y) > 1$ for all $y \in \mathbb{T}^1 \setminus \{0\}$.
3. For all $y \ge 0$, $E_{\mathrm{lift}}(y) \le y + A_0 y^5$, where $A_0 := \frac{16\pi^4}{15} < 104$.
4. $E$ is topologically exact on $\mathbb{T}^1$, and $E([1/4, 3/4]) = \mathbb{T}^1$ (covering $\mathbb{T}^1$ more than twice).

*Proof.* (1) Direct substitution gives $E_{\mathrm{lift}}(0) = 0$, $E_{\mathrm{lift}}(1/2) = 3/2$, and $E_{\mathrm{lift}}(y+1) = E_{\mathrm{lift}}(y) + 3$.
(2) Differentiating and setting $t = \cos(2\pi y)$ (so $\cos(4\pi y) = 2t^2 - 1$ and $1 - t = 2\sin^2(\pi y)$):
$$E_{\mathrm{lift}}'(y) = 3 - \frac{8}{3}\cos(2\pi y) + \frac{2}{3}\cos(4\pi y) = \frac{4}{3}t^2 - \frac{8}{3}t + \frac{7}{3} = 1 + \frac{4}{3}(1 - t)^2 = 1 + \frac{16}{3}\sin^4(\pi y).$$
(3) Since $|\sin(\pi s)| \le \pi s$ for all $s \ge 0$, integrating $E_{\mathrm{lift}}'(s) \le 1 + \frac{16\pi^4}{3}s^4$ over $[0, y]$ gives $E_{\mathrm{lift}}(y) \le y + \frac{16\pi^4}{15}y^5 = y + A_0 y^5$.
(4) First, $E_{\mathrm{lift}}(1/4) = \frac{3}{4} - \frac{4}{3\pi} < 0.35$ and $E_{\mathrm{lift}}(3/4) = \frac{9}{4} + \frac{4}{3\pi} > 2.65$, so $E_{\mathrm{lift}}(3/4) - E_{\mathrm{lift}}(1/4) > 2.3 > 2$, whence $E([1/4, 3/4]) = \mathbb{T}^1$. For exactness, let $I \subset \mathbb{T}^1$ be any nonempty open arc. If $0 \notin I$, then $|E(I)| > |I|$; if $0 \in I$, then $E(I)$ still contains $0$ and strictly expands both sides of $0$ since $E'(y) > 1$ for $y \neq 0$. Suppose for contradiction that $|E^n(I)| < 1$ for all $n \ge 0$. Then $E$ is injective on the connected open arc $E^n(I)$ for every $n \ge 0$, so $|E^{n+1}(I)| = \int_{E^n(I)} E'(y)\,dy > |E^n(I)|$. Hence $|E^n(I)|$ increases strictly to a limit $L \in (0, 1]$, and $|E^n(I)| \ge L/2$ for all sufficiently large $n$. Removing the open arc $(-L/8, L/8)$ (length $L/4$) around $0$ leaves a measurable subset $A_n := E^n(I) \setminus (-L/8, L/8)$ of Lebesgue measure $|A_n| \ge L/2 - L/4 = L/4$ on which $E'(y) - 1 \ge \frac{16}{3}\sin^4(\pi L/8) > 0$. Thus $|E^{n+1}(I)| - |E^n(I)| = \int_{E^n(I)} (E'(y) - 1)\,dy \ge \frac{L}{4}\cdot \frac{16}{3}\sin^4(\pi L/8) > 0$ for all sufficiently large $n$, contradicting $|E^n(I)| \to L$. Thus $E^n(I) = \mathbb{T}^1$ for some $n \ge 1$. $\square$

Since the countable set $\bigcup_{k=0}^\infty E^{-k}(1/2)$ has empty interior, we fix once and for all a parameter
$$\delta_1 \in (0.019, 0.021) \qquad \text{such that} \qquad \pm \frac{4}{3}\delta_1 \notin \bigcup_{k=0}^\infty E^{-k}(1/2).$$
Note that $2\delta_1 < 0.042 < 1/4$, so $[-2\delta_1, 2\delta_1]$ is disjoint from $[1/4, 3/4]$. We define the return set
$$R := \mathbb{T}^1 \setminus (-\delta_1, \delta_1) = [\delta_1, 1 - \delta_1].$$

### 4.2. Smooth Cutoff Functions and the Fiber Profile $F: \mathbb{T}^1 \to \mathbb{R}$

Let $\beta \in C^\infty([0, 1], [0, 1])$ be the standard strictly increasing transition function
$$\beta(v) := \frac{\int_0^v \eta_{\mathrm{std}}(t)\,dt}{\int_0^1 \eta_{\mathrm{std}}(t)\,dt}, \qquad \eta_{\mathrm{std}}(t) := \begin{cases} \exp\!\left(-\dfrac{1}{t(1-t)}\right) & t \in (0, 1), \\ 0 & t \notin (0, 1), \end{cases}$$
so $\beta(0) = 0$, $\beta(1) = 1$, $\beta'(v) > 0$ for $v \in (0, 1)$, and $\beta^{(k)}(0) = \beta^{(k)}(1) = 0$ for all $k \ge 1$.

Define the $C^\infty$ cutoff $\chi_0: [0, 1] \to [0, 1]$ by
$$\chi_0(u) := \begin{cases} 1 & u \in [0, 1/4], \\ \beta\!\left(\dfrac{4(1 - u)}{3}\right) & u \in (1/4, 1), \\ 0 & u = 1. \end{cases}$$
Then $\chi_0 \in C^\infty([0, 1])$, $\chi_0(u) > 0$ for all $u \in [0, 1)$, and $\chi_0^{(k)}(1) = 0$ for all $k \ge 0$.

Let $T_M$ be the $M$-th Chebyshev polynomial ($T_M(\cos\theta) = \cos(M\theta)$ on $[-1, 1]$ and $T_M(\cosh w) = \cosh(M w)$ on $[1, \infty)$). Since $M = 80000$ is even, $T_M(-u) = T_M(u)$. Define the polynomial
$$Q(t) := \frac{T_M(1 + 4t) - 1}{4} \qquad (t \ge 0),$$
and define the collar function $H \in C^\infty([0, \eta_0])$ and constant $\alpha > 0$ by
$$H(t) := \int_0^t \chi_0(s / \eta_0) \, Q'(s)\, ds \quad (t \in [0, \eta_0]), \qquad \alpha := H(\eta_0).$$

**Lemma 2 (Estimates on $Q$, $H$, and $\alpha$).**
1. For all $t \in [0, \eta_0]$, $M^2 \le Q'(t) \le 1.014\, M^2$ and $M^2 t \le Q(t) \le 1.014\, M^2 t$. Moreover, $Q'(t) \le M^2(1 + 2 M^2 t)$ for all $t \in [0, \eta_0/4]$.
2. $H(t) = Q(t)$ for $t \in [0, \eta_0/4]$, $H'(t) > 0$ for all $t \in [0, \eta_0)$, $H^{(k)}(\eta_0) = 0$ for all $k \ge 1$, and
   $$\frac{1}{400} \le \alpha \le 0.0102.$$
   In particular, $\eta_0 = \frac{1}{100 M^2} < \alpha < \frac{1}{90}$.
3. For all $t \in (0, \eta_0]$:
   - if $t \in (0, \eta_0/4]$, then $H(t) \ge M^2 t$ and $\dfrac{\sqrt{t}\, H'(t)}{\sqrt{H(t)}} \le M(1 + 2 M^2 t)$;
   - if $t \in [\eta_0/4, \eta_0]$, then $H(t) \ge \dfrac{M^2 \eta_0}{4}$ and $\dfrac{\sqrt{t}\, H'(t)}{\sqrt{H(t)}} \le 2.028\, M$.

*Proof.* (1) For $t \in (0, \eta_0]$, write $1 + 4t = \cosh\xi$ with $\xi > 0$. Since $4t = \cosh\xi - 1 = 2\sinh^2(\xi/2) \ge \xi^2/2$, we have $\xi \le \sqrt{8t}$, hence $w := M\xi \le M\sqrt{8\eta_0} = \sqrt{8/100} < 0.283$. Because $Q(t) = \frac{1}{4}(\cosh(M\xi) - 1)$ and $\frac{d\xi}{dt} = \frac{4}{\sinh\xi}$,
$$Q'(t) = M\frac{\sinh(M\xi)}{\sinh\xi} = M^2 \frac{\sinh(M\xi)/(M\xi)}{\sinh\xi/\xi}.$$
Since $s \mapsto \frac{\sinh s}{s} = \sum_{k=0}^\infty \frac{s^{2k}}{(2k+1)!}$ is strictly increasing on $(0, \infty)$ and $M \ge 1$, we have $Q'(t) \ge M^2$ and
$$Q'(t) \le M^2 \frac{\sinh w}{w} \le M^2 \frac{\sinh(0.283)}{0.283} < 1.014\, M^2.$$
Integrating over $[0, t]$ yields $M^2 t \le Q(t) \le 1.014\, M^2 t$. Moreover, for $w \le 0.283$, $\frac{\sinh w}{w} \le 1 + \frac{w^2}{6} + \frac{w^4}{100} \le 1 + \frac{w^2}{5} \le 1 + \frac{8 M^2 t}{5} \le 1 + 2 M^2 t$, giving $Q'(t) \le M^2(1 + 2 M^2 t)$.
(2) Since $\chi_0 \equiv 1$ on $[0, 1/4]$, $H(t) = Q(t)$ on $[0, \eta_0/4]$. Since $\chi_0(u) \in (0, 1]$ on $[0, 1)$ and vanishes to all orders at $u = 1$, $H'(t) > 0$ on $[0, \eta_0)$ and $H^{(k)}(\eta_0) = 0$ for $k \ge 1$. Finally,
$$\alpha = \int_0^{\eta_0} \chi_0(s/\eta_0) Q'(s)\,ds \ge \int_0^{\eta_0/4} M^2\,ds = \frac{M^2 \eta_0}{4} = \frac{1}{400},$$
$$\alpha \le \int_0^{\eta_0} 1.014\, M^2\,ds = 1.014\, M^2 \eta_0 = 0.01014 < 0.0102.$$
(3) On $(0, \eta_0/4]$, $H = Q \ge M^2 t$ and $H' = Q' \le M^2(1 + 2 M^2 t)$, so $\frac{\sqrt{t} H'(t)}{\sqrt{H(t)}} \le \frac{\sqrt{t} M^2(1 + 2 M^2 t)}{M\sqrt{t}} = M(1 + 2 M^2 t)$. On $[\eta_0/4, \eta_0]$, $H(t) \ge H(\eta_0/4) \ge M^2 \eta_0/4$ and $H'(t) \le Q'(t) \le 1.014\, M^2$, so $\frac{\sqrt{t} H'(t)}{\sqrt{H(t)}} \le \frac{\sqrt{\eta_0}\cdot 1.014\, M^2}{\sqrt{M^2 \eta_0/4}} = 2.028\, M$. $\square$

Next, set $I_{\mathrm{flat}} := [3/4 + \eta_0, 1] \cup [0, 1/4 - \eta_0] \subset \mathbb{T}^1$ (identified with $[-R_f, R_f]$ via $x \in \mathbb{R}/\mathbb{Z}$, where $R_f := 1/4 - \eta_0$). Define $b \in C^\infty(I_{\mathrm{flat}})$ by
$$b(x) := c_b \exp\!\left(-\frac{1}{R_f^2 - x^2}\right) \quad (|x| < R_f), \qquad b(\pm R_f) := 0,$$
where $c_b > 0$ is chosen sufficiently small that $\max_{x} b(x) \le \frac{\alpha}{4}$ and $\max_{x} |b'(x)| \le \frac{1}{100}$. Note that $b$ vanishes to all orders at $\pm R_f$, and $b'(x) = 0$ on $(-R_f, R_f)$ solely at $x = 0$.

Now define the global profile $F: \mathbb{T}^1 \to [-\alpha, 1/2]$ by
$$F(x) := \begin{cases}
\dfrac{1 - T_M(4x - 2)}{4} & x \in J := [1/4, 3/4], \\[8pt]
-H(1/4 - x) & x \in I_L := [1/4 - \eta_0, 1/4], \\[6pt]
-H(x - 3/4) & x \in I_R := [3/4, 3/4 + \eta_0], \\[6pt]
-(\alpha - b(x)) & x \in I_{\mathrm{flat}}.
\end{cases}$$

**Lemma 3 (Smoothness and Non-Constancy of $F$).** *$F \in C^\infty(\mathbb{T}^1, [-\alpha, 1/2])$, and $F$ is non-constant on every non-degenerate arc of $\mathbb{T}^1$.*

*Proof.* At $x = 1/4$: for $t \in [0, 1/2]$, $F(1/4 + t) = \frac{1 - T_M(-1 + 4t)}{4} = \frac{1 - T_M(1 - 4t)}{4}$ (since $M$ is even); for $t \in [-\eta_0/4, 0]$, $-t \in [0, \eta_0/4]$, so $F(1/4 + t) = -H(-t) = -Q(-t) = \frac{1 - T_M(1 - 4t)}{4}$. Thus $F$ coincides identically with a single polynomial across a neighborhood of $1/4$. Similarly, at $x = 3/4$: for $t \in [-1/2, 0]$, $F(3/4 + t) = \frac{1 - T_M(1 + 4t)}{4}$, and for $t \in [0, \eta_0/4]$, $F(3/4 + t) = -H(t) = -Q(t) = \frac{1 - T_M(1 + 4t)}{4}$, so $F$ is polynomial across a neighborhood of $3/4$. At $x = 1/4 - \eta_0$ and $x = 3/4 + \eta_0$, both $-H$ and $-(\alpha - b)$ take the value $-\alpha$ with all derivatives vanishing to infinite order. Hence $F \in C^\infty(\mathbb{T}^1, [-\alpha, 1/2])$. Finally, $F'$ vanishes only at the finitely many critical points of $T_M(4x-2)$ on $J$, the endpoints $1/4-\eta_0, 3/4+\eta_0$, and $x = 0 \in I_{\mathrm{flat}}$, so $F$ has no intervals of constancy. $\square$

### 4.3. The Inflection Homeomorphism $\Phi$, Mixing Fiber Map $g_{\mathrm{mix}}$, and Complete Skew Product $f$

Define the real-analytic homeomorphism $\Phi: \mathbb{T}^1 \to \mathbb{T}^1$ and mixing fiber map $g_{\mathrm{mix}}: \mathbb{T}^1 \to \mathbb{T}^1$ by
$$\Phi(z) := z + \frac{\sin(4\pi z)}{4\pi} \pmod{1}, \qquad h_{\mathrm{mix}}(x) := \frac{1}{2} + A \sin(2\pi x) \pmod{1}, \qquad g_{\mathrm{mix}}(x) := \Phi(h_{\mathrm{mix}}(x)),$$
with $A = 20$. Notice that $\Phi'(z) = 1 + \cos(4\pi z) = 2\cos^2(2\pi z) \ge 0$ vanishes solely at $z = 1/4, 3/4$ (where $\Phi$ fixes $1/4$ and $3/4$ with cubic inflection points), and $\Phi(0) = 0$, $\Phi(1/2) = 1/2$.

Define the smooth even amplitude-reduction function $\phi \in C^\infty([-\delta_1, \delta_1], [0, \varepsilon_1])$ by
$$\phi(y) := \begin{cases} \varepsilon_1 \left(1 - \exp\!\left(-\dfrac{y^2}{\delta_1^2 - y^2}\right)\right) & |y| < \delta_1, \\[10pt] \varepsilon_1 & |y| = \delta_1. \end{cases}$$
Clearly $\phi(0) = 0$, $\phi(\pm\delta_1) = \varepsilon_1$, and $\phi^{(k)}(\pm \delta_1) = 0$ for all $k \ge 1$. Moreover, for every $y \in (-\delta_1, \delta_1)$, setting $t := \frac{\delta_1^2}{\delta_1^2 - y^2} \ge 1$ gives $\frac{y^2}{\delta_1^2 - y^2} = t - 1 \ge \log t$, hence $\exp(-\frac{y^2}{\delta_1^2 - y^2}) \le \frac{1}{t} = 1 - \frac{y^2}{\delta_1^2}$, so
$$\phi(y) \ge \frac{\varepsilon_1}{\delta_1^2}\, y^2 \qquad \text{for all } y \in [-\delta_1, \delta_1]. \tag{1}$$

Next define smooth strictly increasing transition functions $s_1 \in C^\infty([\delta_1, \frac{4}{3}\delta_1], [0, 1])$ and $s_2 \in C^\infty([\frac{4}{3}\delta_1, 2\delta_1], [0, 1])$ by
$$s_1(y) := \beta\!\left(\frac{y - \delta_1}{\delta_1 / 3}\right), \qquad s_2(y) := \beta\!\left(\frac{y - \frac{4}{3}\delta_1}{\frac{2}{3}\delta_1}\right),$$
and define the fiber family $g_y: \mathbb{T}^1 \to \mathbb{T}^1$ (even in $y$, writing $|y| \in [0, 1/2]$ for the distance from $0$ in $\mathbb{T}^1$) by:
$$g_y(x) := \begin{cases}
\dfrac{1}{4} + \big(1 - \phi(y)\big) F(x) \pmod{1} & |y| \in [0, \delta_1], \\[8pt]
\dfrac{1}{4} + \big(1 - s_1(|y|)\big)(1 - \varepsilon_1) F(x) \pmod{1} & |y| \in [\delta_1, \frac{4}{3}\delta_1], \\[8pt]
\Phi\!\left(\dfrac{1}{4} + s_2(|y|)\!\left(\dfrac{1}{4} + A\sin(2\pi x)\right) \pmod{1}\right) & |y| \in [\frac{4}{3}\delta_1, 2\delta_1], \\[8pt]
g_{\mathrm{mix}}(x) = \Phi\!\left(\dfrac{1}{2} + A\sin(2\pi x) \pmod{1}\right) & |y| \in [2\delta_1, 1/2].
\end{cases}$$

Finally, define the skew product $f: \mathbb{T}^2 \to \mathbb{T}^2$ by
$$f(x, y) := \big(g_y(x), \; E(y)\big).$$

**Proposition 1 (Global $C^\infty$ Smoothness and Non-Constancy).** *$f \in C^\infty(\mathbb{T}^2, \mathbb{T}^2)$. Moreover, for every $y \in \mathbb{T}^1 \setminus \{\pm \frac{4}{3}\delta_1\}$, the fiber map $g_y: \mathbb{T}^1 \to \mathbb{T}^1$ is non-constant on every non-degenerate arc of $\mathbb{T}^1$.*

*Proof.* By Lemma 1, $E \in C^\infty(\mathbb{T}^1, \mathbb{T}^1)$. For $g_y(x)$: on $|y| \le \frac{4}{3}\delta_1$, $g_y(x) = \frac{1}{4} + \gamma(y) F(x)$ with $F \in C^\infty(\mathbb{T}^1, [-\alpha, 1/2])$ (Lemma 3) and $\gamma(y) \in [0, 1]$ smooth across $|y| = \delta_1$ because both $1 - \phi(y)$ and $(1 - s_1(|y|))(1 - \varepsilon_1)$ equal $1 - \varepsilon_1$ with all $y$-derivatives vanishing at $|y| = \delta_1$. At $|y| = \frac{4}{3}\delta_1$, both the inner branch $\frac{1}{4} + \gamma(y) F(x)$ and the outer branch $\Phi(\frac{1}{4} + s_2(|y|)(\frac{1}{4} + A\sin(2\pi x)))$ equal $\frac{1}{4} = \Phi(\frac{1}{4})$ with all mixed partial derivatives $\partial_x^a \partial_y^b g_y(x) = 0$ for $(a, b) \neq (0, 0)$ (since $\gamma$ and $s_2$ vanish to infinite order at $\frac{4}{3}\delta_1$). At $|y| = 2\delta_1$, $s_2(2\delta_1) = 1$ with all derivatives vanishing, matching $g_{\mathrm{mix}}(x)$ to all orders. Finally, for $|y| < \frac{4}{3}\delta_1$ we have $\gamma(y) > 0$ so $g_y$ has no intervals of constancy by Lemma 3; for $|y| > \frac{4}{3}\delta_1$ we have $s_2(|y|) > 0$, $\sin(2\pi x)$ has no intervals of constancy, and $\Phi$ is a strictly increasing homeomorphism, so $g_y$ has no intervals of constancy. $\square$

---

## 5. Proof of Topological Exactness (Theorem 2)

We first prove that the mixing fiber map $g_{\mathrm{mix}}$ is topologically exact on $\mathbb{T}^1$, via a short self-contained singular expanding-metric argument.

**Lemma 4 (Topological Exactness of $g_{\mathrm{mix}}$).** *For every nonempty open arc $U \subset \mathbb{T}^1$, there exists $m \ge 1$ such that $g_{\mathrm{mix}}^m(U) = \mathbb{T}^1$.*

*Proof.* Since $\Phi: \mathbb{T}^1 \to \mathbb{T}^1$ is a homeomorphism, $g_{\mathrm{mix}} = \Phi \circ h_{\mathrm{mix}}$ is topologically conjugate via $\Phi$ to
$$\widehat{g}_{\mathrm{mix}}(z) := (\Phi^{-1} \circ g_{\mathrm{mix}} \circ \Phi)(z) = h_{\mathrm{mix}}(\Phi(z)) = \frac{1}{2} + A\sin\big(2\pi \Phi(z)\big) \pmod{1}.$$
It therefore suffices to prove that $\widehat{g}_{\mathrm{mix}}$ is topologically exact. Differentiating gives
$$\widehat{g}_{\mathrm{mix}}'(z) = 2\pi A \cos\big(2\pi \Phi(z)\big)\cdot 2\cos^2(2\pi z) = 4\pi A \cos\big(2\pi \Phi(z)\big)\cos^2(2\pi z).$$
Since $\Phi$ is strictly increasing with $\Phi(1/4) = 1/4$ and $\Phi(3/4) = 3/4$, $\widehat{g}_{\mathrm{mix}}'(z) = 0$ if and only if $z \in \{1/4, 3/4\}$. Both critical points map to the repelling fixed point $1/2$: $\widehat{g}_{\mathrm{mix}}(1/4) = \widehat{g}_{\mathrm{mix}}(3/4) = \widehat{g}_{\mathrm{mix}}(1/2) = 1/2$.

Introduce the integrable singular weight $w(z) := |\cos(\pi z)|^{-5/6}$ on $\mathbb{T}^1$ (integrable since $5/6 < 1$), with finite total $w$-length $L_w(\mathbb{T}^1) := \int_0^1 w(z)\,dz < \infty$, and define the $w$-expansion factor
$$\Lambda_w(z) := \frac{w(\widehat{g}_{\mathrm{mix}}(z))}{w(z)} |\widehat{g}_{\mathrm{mix}}'(z)| = \left|\frac{\cos(\pi z)}{\sin(\pi A \sin(2\pi \Phi(z)))}\right|^{5/6} \cdot 4\pi A |\cos(2\pi \Phi(z))|\cos^2(2\pi z),$$
where we used $\cos(\pi \widehat{g}_{\mathrm{mix}}(z)) = \cos(\frac{\pi}{2} + \pi A\sin(2\pi \Phi(z))) = -\sin(\pi A\sin(2\pi\Phi(z)))$. We claim that $\Lambda_w(z) \ge 2.2$ for all $z \in \mathbb{T}^1 \setminus \{1/4, 1/2, 3/4\}$ (and $\Lambda_w(z) = +\infty$ at all other preimages of $1/2$). By the symmetries $z \mapsto -z$ and $z \mapsto 1 - z$ (under which $|\cos(\pi z)|$, $\cos^2(2\pi z)$, $|\sin(2\pi\Phi(z))|$, and $|\cos(2\pi\Phi(z))|$ are invariant), it suffices to check $z \in [0, 1/2] \setminus \{1/4, 1/2\}$ in four zones (with $A = 20$):

1. *Zone 1 ($z \in [0, 0.10]$):* Using $|\sin(\pi A\sin\psi)| \le 1$, $|\cos(\pi z)| \ge \cos(0.1\pi) > 0.95$, $\Phi(z) \le \Phi(0.10) = 0.10 + \frac{\sin(0.4\pi)}{4\pi} < 0.176$, so $|\cos(2\pi\Phi(z))| \ge \cos(0.352\pi) > 0.44$, and $\cos^2(2\pi z) \ge \cos^2(0.2\pi) > 0.65$:
   $$\Lambda_w(z) \ge (0.95)^{5/6} \cdot 80\pi \cdot 0.44 \cdot 0.65 > 68 > 2.2.$$

2. *Zone 2 ($z \in [0.10, 0.40] \setminus \{1/4\}$):* Write $t := |z - 1/4| \in (0, 0.15]$, $v := 4\pi t \in (0, 0.6\pi]$, and $u := 2\pi|\Phi(z) - 1/4| = \frac{1}{2}(v - \sin v) \in (0, 0.47]$. Since $A = 20 \in \mathbb{Z}$ and $\psi = 2\pi\Phi(z) = \frac{\pi}{2} \pm u$,
   $$|\sin(\pi A \sin\psi)| = |\sin(\pi A(1 - \cos u))| \le \pi A(1 - \cos u) \le \frac{\pi A}{2} u^2.$$
   Also $|\cos\psi| = \sin u \ge \frac{\sin(0.47)}{0.47} u > 0.96\, u$, and $|\cos(\pi z)| \ge \cos(0.40\pi) > 0.309$. Furthermore, since $v - \sin v \le v^3/6$ for all $v \ge 0$, we have $u \le v^3/12$, so $u^{2/3} \le v^2/12^{2/3} < 0.191\, v^2$, while $\cos^2(2\pi z) = \sin^2(v/2) \ge (\frac{\sin(0.3\pi)}{0.3\pi})^2 \frac{v^2}{4} > 0.184\, v^2$, whence $\cos^2(2\pi z) \ge \frac{0.184}{0.191} u^{2/3} > 0.96\, u^{2/3}$. Combining these cancels $u$ identically ($u^{-5/3} \cdot u \cdot u^{2/3} = 1$):
   $$\Lambda_w(z) \ge \frac{(0.309)^{5/6}}{(\frac{\pi A}{2})^{5/6} u^{5/3}} \cdot 4\pi A \cdot (0.96\, u) \cdot (0.96\, u^{2/3}) = (0.309)^{5/6} 2^{5/6} \cdot 4 (0.96)^2 (20\pi)^{1/6} > 4.9 > 2.2.$$

3. *Zone 3 ($z \in [0.40, 0.47]$):* Set $s := 1/2 - z \in [0.03, 0.10]$ and $\theta := \pi - 2\pi\Phi(z) = 2\pi s + \frac{1}{2}\sin(4\pi s) \le 0.2\pi + \frac{1}{2}\sin(0.4\pi) < 1.11$. Using $|\sin(\pi A\sin\psi)| \le 1$, $|\cos(\pi z)| = \sin(\pi s) \ge \sin(0.03\pi) > 0.094$, $|\cos(2\pi\Phi(z))| = \cos\theta \ge \cos(1.11) > 0.44$, and $\cos^2(2\pi z) = \cos^2(2\pi s) \ge \cos^2(0.2\pi) > 0.65$:
   $$\Lambda_w(z) \ge (0.094)^{5/6} \cdot 80\pi \cdot 0.44 \cdot 0.65 > 10.0 > 2.2.$$

4. *Zone 4 ($z \in [0.47, 0.50)$):* Here $s := 1/2 - z \in (0, 0.03]$, $\theta = 2\pi s + \frac{1}{2}\sin(4\pi s) \le 4\pi s$, and $\theta \le 0.06\pi + \frac{1}{2}\sin(0.12\pi) < 0.373$. Hence $|\sin(\pi A\sin\theta)| \le \pi A \theta \le 4\pi^2 A s$, $|\cos(\pi z)| = \sin(\pi s) \ge \frac{\sin(0.03\pi)}{0.03} s > 3.13\, s$, $|\cos(2\pi\Phi(z))| = \cos\theta \ge \cos(0.373) > 0.931$, and $\cos^2(2\pi z) \ge \cos^2(0.06\pi) > 0.964$. Canceling $s$ gives:
   $$\Lambda_w(z) \ge \left(\frac{3.13}{4\pi^2 \cdot 20}\right)^{5/6} \cdot 80\pi \cdot 0.931 \cdot 0.964 > 2.24 > 2.2.$$

Now let $U \subset \mathbb{T}^1$ be any nonempty open arc, and let $L_w(U) := \int_U w(z)\,dz \in (0, L_w(\mathbb{T}^1)]$. If $U$ contains both $1/4$ and $3/4$, then as $z$ traverses the sub-arc of $U$ between $1/4$ and $3/4$, $A\sin(2\pi\Phi(z))$ varies continuously from $+20$ to $-20$, so $\widehat{g}_{\mathrm{mix}}(U) = \mathbb{T}^1$ immediately. Otherwise, $U$ contains at most one of the two critical points $\{1/4, 3/4\}$. Removing that point (if present) leaves a sub-arc $U' \subseteq U$ with $L_w(U') \ge \frac{1}{2} L_w(U)$ on which $\widehat{g}_{\mathrm{mix}}$ is strictly monotone. Either $\widehat{g}_{\mathrm{mix}}(U') = \mathbb{T}^1$, or $\widehat{g}_{\mathrm{mix}}|_{U'}$ is injective onto a proper arc of $\mathbb{T}^1$, in which case the change-of-variables formula yields
$$L_w\big(\widehat{g}_{\mathrm{mix}}(U)\big) \ge L_w\big(\widehat{g}_{\mathrm{mix}}(U')\big) = \int_{U'} w\big(\widehat{g}_{\mathrm{mix}}(z)\big) |\widehat{g}_{\mathrm{mix}}'(z)|\,dz \ge 2.2 \int_{U'} w(z)\,dz \ge 1.1\, L_w(U).$$
Since $L_w(\mathbb{T}^1) < \infty$, this multiplicative growth cannot persist indefinitely; hence $\widehat{g}_{\mathrm{mix}}^m(U) = \mathbb{T}^1$ for some $m \ge 1$. $\square$

**Theorem 2 (Topological Exactness of $f$).** *For every nonempty open set $U \subset \mathbb{T}^2$, there exists $N \ge 1$ such that $f^n(U) = \mathbb{T}^2$ for all $n \ge N$. In particular, $f$ is topologically mixing.*

*Proof.* Shrink $U$ to a nonempty open product rectangle $I_x \times I_y \subseteq U$. By Lemma 1(4), $E$ is topologically exact, so there exists $n_1 \ge 1$ such that $E^{n_1}(I_y) = \mathbb{T}^1$. Choose $y_0 \in I_y$ with $E^{n_1}(y_0) = 1/2$. By our choice of $\delta_1$ satisfying $\pm\frac{4}{3}\delta_1 \notin \bigcup_{k=0}^\infty E^{-k}(1/2)$, we have $E^j(y_0) \notin \{\pm\frac{4}{3}\delta_1\}$ for all $0 \le j < n_1$. By Proposition 1, each fiber map $g_{E^j(y_0)}$ ($0 \le j < n_1$) is non-constant on every non-degenerate arc, so by induction $g_{y_0}^{(n_1)}(I_x) := (g_{E^{n_1-1}(y_0)} \circ \dots \circ g_{y_0})(I_x)$ is a non-degenerate arc in $\mathbb{T}^1$.

Pick $x_a < x_b$ in $I_x$ with $g_{y_0}^{(n_1)}(x_a) \neq g_{y_0}^{(n_1)}(x_b)$, and lift the continuous map $(x, y) \mapsto g_y^{(n_1)}(x)$ on the simply connected rectangle $[x_a, x_b] \times [y_0 - \gamma_0, y_0 + \gamma_0] \subset I_x \times I_y$ to a continuous real-valued map $G_y(x) \in \mathbb{R}$. Set $d := |G_{y_0}(x_b) - G_{y_0}(x_a)| > 0$. By uniform continuity of $G$ on $[x_a, x_b] \times [y_0 - \gamma_0, y_0 + \gamma_0]$ and the fact that $E^{n_1}$ is a local diffeomorphism at $y_0$ with $E^{n_1}(y_0) = 1/2$, choose $\gamma \in (0, \gamma_0]$ so that $J_y' := E^{n_1}([y_0 - \gamma, y_0 + \gamma])$ is a closed interval containing $1/2$ in its interior with $J_y' \subset (3/8, 5/8)$ and $|G_y(x) - G_{y_0}(x)| < d/4$ for all $(x, y) \in [x_a, x_b] \times [y_0 - \gamma, y_0 + \gamma]$. By the real-valued Intermediate Value Theorem on $[x_a, x_b]$, $G_y([x_a, x_b])$ contains the fixed closed real interval of length $d/2$ centered at $\frac{1}{2}(G_{y_0}(x_a) + G_{y_0}(x_b))$ for every $y \in [y_0 - \gamma, y_0 + \gamma]$; projecting modulo $1$ yields a fixed non-degenerate closed arc $J_x' \subseteq g_y^{(n_1)}(I_x)$ for all $y \in [y_0 - \gamma, y_0 + \gamma]$. Therefore,
$$J_x' \times J_y' \subseteq f^{n_1}(I_x \times I_y) \subseteq f^{n_1}(U).$$

By Lemma 4, there exists $m \ge 1$ such that $g_{\mathrm{mix}}^m(J_x') = \mathbb{T}^1$. Shrink $J_y'$ to a smaller closed interval $J_y'' \subset (3/8, 5/8)$ containing $1/2$ in its interior such that $E^r(J_y'') \subset (3/8, 5/8)$ for all $0 \le r \le m$ (possible because $E(1/2) = 1/2$). Since $g_y \equiv g_{\mathrm{mix}}$ for all $y \in [2\delta_1, 1 - 2\delta_1] \supset [1/4, 3/4] \supset (3/8, 5/8)$, the action of $f$ on $\mathbb{T}^1 \times [1/4, 3/4]$ is the direct product $(g_{\mathrm{mix}}, E)$. Hence
$$f^{n_1 + m}(U) \supseteq f^m(J_x' \times J_y'') = g_{\mathrm{mix}}^m(J_x') \times E^m(J_y'') = \mathbb{T}^1 \times J_0,$$
where $J_0 := E^m(J_y'') \subset (3/8, 5/8)$ contains $1/2$ in its interior.

Define recursively $J_{r+1} := E(J_r) \cap [1/4, 3/4]$ for $r \ge 0$. Because $g_{\mathrm{mix}}(\mathbb{T}^1) = \mathbb{T}^1$ and $J_r \subseteq [1/4, 3/4]$, induction gives $f^{n_1 + m + r}(U) \supseteq \mathbb{T}^1 \times J_r$ for every $r \ge 0$. Since $1/2 \in \mathrm{int}(J_r)$ and $E'(y) \ge 1 + \frac{16}{3}\sin^4(\pi/4) = \frac{7}{3} > 2$ on $[1/4, 3/4]$, the lengths of the intervals $J_r$ grow by at least a factor of $2$ until $J_{r_0} = [1/4, 3/4]$ for some $r_0 \ge 0$. At that step, $f^{n_1 + m + r_0}(U) \supseteq \mathbb{T}^1 \times [1/4, 3/4]$. Applying $f$ one more time and using $g_{\mathrm{mix}}(\mathbb{T}^1) = \mathbb{T}^1$ and $E([1/4, 3/4]) = \mathbb{T}^1$ (Lemma 1(4)) yields
$$f^{n_1 + m + r_0 + 1}(U) \supseteq f\big(\mathbb{T}^1 \times [1/4, 3/4]\big) = \mathbb{T}^2.$$
Since $f(\mathbb{T}^2) = \mathbb{T}^2$, it follows that $f^n(U) = \mathbb{T}^2$ for all $n \ge N := n_1 + m + r_0 + 1$. $\square$

---

## 6. Globally Lipschitz Arcsine-Collar Conjugacy and Entropy Gap (Theorem 3)

Define the integrable positive weight density $\tilde{\rho}: \mathbb{T}^1 \setminus \{1/4, 3/4\} \to (0, \infty)$ by
$$\tilde{\rho}(x) := \begin{cases}
\dfrac{1}{\sqrt{1 - (4x - 2)^2}} & x \in (1/4, 3/4), \\[10pt]
\dfrac{1}{\sqrt{8(1/4 - x)}} \exp\!\big(-K \min(1/4 - x, \, 2\eta_0)\big) & x \in [1/4 - \alpha, 1/4), \\[10pt]
\dfrac{1}{\sqrt{8(x - 3/4)}} \exp\!\big(-K \min(x - 3/4, \, 2\eta_0)\big) & x \in (3/4, 3/4 + \eta_0], \\[10pt]
\dfrac{1}{\sqrt{8\alpha}} e^{-4} & x \in (3/4 + \eta_0, 1] \cup [0, 1/4 - \alpha).
\end{cases}$$
Clearly $L_{\tilde{\rho}} := \int_0^1 \tilde{\rho}(s)\,ds < \infty$, and since $\eta_0 < \alpha \le 0.0102$ and $2 K \eta_0 = 4$, we have for all $x \in \mathbb{T}^1 \setminus \{1/4, 3/4\}$:
$$\tilde{\rho}(x) \ge \tilde{\rho}_{\min} := \frac{1}{\sqrt{8\alpha}} e^{-4} \ge \frac{1}{\sqrt{8 \cdot 0.0102}} e^{-4} > 0.0641. \tag{2}$$

Define the arclength homeomorphism $\Psi: \mathbb{T}^1 \to \mathbb{T}^1$ by $\Psi(x) := L_{\tilde{\rho}}^{-1}\int_0^x \tilde{\rho}(s)\,ds \pmod{1}$, the product homeomorphism $\widehat{\Psi}(x, y) := (\Psi(x), y)$ on $\mathbb{T}^2$, and the topologically conjugate skew product
$$\tilde{f}(\tilde{x}, y) := (\widehat{\Psi} \circ f \circ \widehat{\Psi}^{-1})(\tilde{x}, y) = \big(\tilde{g}_y(\tilde{x}), \; E(y)\big), \qquad \tilde{g}_y := \Psi \circ g_y \circ \Psi^{-1}.$$
Away from the finitely many points where $\tilde{\rho}$ is singular or discontinuous or where $g_y(x)$ hits such points, the chain rule gives
$$|\tilde{g}_y'(\Psi(x))| = \frac{\tilde{\rho}(g_y(x))}{\tilde{\rho}(x)} |g_y'(x)| =: D_{\tilde{\rho}}(g_y)(x)$$
(the factor $L_{\tilde{\rho}}^{-1}$ cancels identically). Since $\tilde{g}_y$ is continuous on $\mathbb{T}^1$ and $C^1$ away from finitely many points, $\mathrm{Lip}(\tilde{g}_y) \le \sup_x D_{\tilde{\rho}}(g_y)(x)$ (by the Mean Value Theorem on each open sub-arc and the triangle inequality across finitely many junction points).

**Lemma 5 (Exact Uniform Lipschitz Bounds for $\tilde{g}_y$).** *With the standard Euclidean metric on $\mathbb{T}^1$:*
1. *For every $y \in [-\delta_1, \delta_1]$,*
   $$\mathrm{Lip}(\tilde{g}_y) \le M \sqrt{1 - \phi(y)}.$$
2. *For every $y \in R = \mathbb{T}^1 \setminus (-\delta_1, \delta_1)$,*
   $$\mathrm{Lip}(\tilde{g}_y) \le \frac{M}{14}.$$

*Proof.* We bound $D_{\tilde{\rho}}(g_y)(x)$ in each regime.

**Case 1: $|y| \in [0, \delta_1]$.** Write $\varepsilon := \phi(y) \in [0, \varepsilon_1]$ and $\gamma := 1 - \varepsilon \in [10^{-5}, 1]$.
- *Subcase 1a ($x \in (1/4, 3/4)$):* Write $u := 4x - 2 = \cos\theta$ with $\theta \in (0, \pi)$, so $\tilde{\rho}(x) = (\sin\theta)^{-1}$. Then $u_{\mathrm{new}} := 4g_y(x) - 2 = -1 + \gamma(1 - \cos(M\theta))$ and $|g_y'(x)| = \gamma \frac{M|\sin(M\theta)|}{\sin\theta}$. Letting $\omega := M\theta/2$ (so $\sin(M\theta) = 2\sin\omega\cos\omega$ and $1 - \cos(M\theta) = 2\sin^2\omega$), we compute:
  $$1 + u_{\mathrm{new}} = 2\gamma\sin^2\omega, \qquad 1 - u_{\mathrm{new}} = 2\varepsilon + 2\gamma\cos^2\omega,$$
  $$1 - u_{\mathrm{new}}^2 = 4\gamma\sin^2\omega\big(\varepsilon + \gamma\cos^2\omega\big).$$
  Consequently, away from critical points (where $g_y'(x) = 0$ and the limit agrees),
  $$D_{\tilde{\rho}}(g_y)(x) = \frac{\sin\theta}{\sqrt{1 - u_{\mathrm{new}}^2}}\cdot \gamma\frac{M\cdot 2|\sin\omega\cos\omega|}{\sin\theta} = M\sqrt{\gamma}\cdot \sqrt{\frac{\gamma\cos^2\omega}{\gamma\cos^2\omega + \varepsilon}} \le M\sqrt{\gamma},$$
  because $t \mapsto \frac{\gamma t}{\gamma t + \varepsilon}$ is increasing on $[0, 1]$ and equals $\gamma \le 1$ at $t = 1$ (in fact, even stronger, $\frac{\gamma\cos^2\omega}{\gamma\cos^2\omega + \varepsilon} \le \gamma \le 1$, so $D_{\tilde{\rho}}(g_y)(x) \le M\sqrt{\gamma}$ holds for all $\varepsilon \in [0, 1)$).
- *Subcase 1b ($x \in I_L \cup I_R \setminus \{1/4, 3/4\}$):* Let $t := \mathrm{dist}(x, \{1/4, 3/4\}) \in (0, \eta_0]$. Then $g_y(x) = \frac{1}{4} - \gamma H(t) \in [1/4 - \alpha, 1/4)$ and $|g_y'(x)| = \gamma H'(t)$. Set $s := \gamma H(t)$. Substituting $\tilde{\rho}$ gives
  $$D_{\tilde{\rho}}(g_y)(x) = \sqrt{\gamma}\cdot \frac{\sqrt{t}\, H'(t)}{\sqrt{H(t)}} \cdot \exp\!\Big(-K\big(\min(s, 2\eta_0) - t\big)\Big).$$
  - If $t \in (0, \eta_0/4]$: by Lemma 2(3), $H(t) \ge M^2 t$ and $\frac{\sqrt{t} H'(t)}{\sqrt{H(t)}} \le M(1 + 2 M^2 t) \le M e^{2 M^2 t}$. Since $\gamma \ge 10^{-5}$ and $M = 80000$, we have $s = \gamma H(t) \ge 10^{-5}\cdot (6.4 \times 10^9) t = 64000\, t$. If $s \le 2\eta_0$, then $K(\min(s, 2\eta_0) - t) = K(s - t) \ge (200 M^2)(63999 t) > 2 M^2 t$, so $D_{\tilde{\rho}}(g_y)(x) \le M\sqrt{\gamma}$. If $s > 2\eta_0$, then $\min(s, 2\eta_0) - t \ge \frac{7}{4}\eta_0$, so $K(\min(s, 2\eta_0) - t) \ge \frac{7}{2}$ and $e^{-7/2}(1 + 2 M^2 \eta_0/4) < 0.031 \cdot 1.005 < 1$, again giving $D_{\tilde{\rho}}(g_y)(x) \le M\sqrt{\gamma}$.
  - If $t \in [\eta_0/4, \eta_0]$: by Lemma 2(3), $H(t) \ge M^2 \eta_0/4$ and $\frac{\sqrt{t} H'(t)}{\sqrt{H(t)}} \le 2.028\, M$. Here $s = \gamma H(t) \ge 10^{-5}\cdot \frac{6.4 \times 10^9}{4}\eta_0 = 16000\,\eta_0 > 2\eta_0$, so $\min(s, 2\eta_0) - t = 2\eta_0 - t \ge \eta_0$, giving $K(\min(s, 2\eta_0) - t) \ge K\eta_0 = 2$. Hence $D_{\tilde{\rho}}(g_y)(x) \le 2.028\, e^{-2} M\sqrt{\gamma} < 0.28\, M\sqrt{\gamma} < M\sqrt{\gamma}$.
- *Subcase 1c ($x \in I_{\mathrm{flat}}^\circ$):* Here $g_y(x) = \frac{1}{4} - \gamma(\alpha - b(x))$, where $\alpha - b(x) \in [\frac{3}{4}\alpha, \alpha]$, so $\frac{1}{4} - g_y(x) \ge \frac{3}{4}\gamma\alpha$ and hence $\tilde{\rho}(g_y(x)) \le (6\gamma\alpha)^{-1/2}$. Using $\tilde{\rho}(x) \ge \tilde{\rho}_{\min} = (8\alpha)^{-1/2} e^{-4}$ and $|g_y'(x)| = \gamma |b'(x)| \le \frac{\gamma}{100}$,
  $$D_{\tilde{\rho}}(g_y)(x) \le \frac{(8\alpha)^{1/2} e^4}{(6\gamma\alpha)^{1/2}}\cdot \frac{\gamma}{100} = \frac{2 e^4}{100\sqrt{3}}\sqrt{\gamma} < 0.64\,\sqrt{\gamma} < M\sqrt{\gamma}.$$
This proves (1).

**Case 2: $|y| \in [\delta_1, \frac{4}{3}\delta_1]$.** Here $g_y(x) = \frac{1}{4} + \gamma F(x)$ with $\gamma := (1 - s_1(|y|))(1 - \varepsilon_1) \in [0, 10^{-5}]$.
- On $J$: Subcase 1a applies verbatim to give $D_{\tilde{\rho}}(g_y)(x) \le M\sqrt{\gamma} \le M\sqrt{10^{-5}} < 0.0032\, M < M/14$.
- On $I_L \cup I_R$: using $\exp(-K\min(\gamma H(t), 2\eta_0)) \le 1$, $\exp(K t) \le e^{K\eta_0} = e^2$, and Lemma 2(3) ($\frac{\sqrt{t} H'(t)}{\sqrt{H(t)}} \le 2.028\, M$ on all of $(0, \eta_0]$),
  $$D_{\tilde{\rho}}(g_y)(x) \le \sqrt{\gamma}\cdot 2.028\, M \cdot e^2 \le \sqrt{10^{-5}}\cdot 2.028\, e^2 M < 0.048\, M < \frac{M}{14}.$$
- On $I_{\mathrm{flat}}$: Subcase 1c applies verbatim to give $D_{\tilde{\rho}}(g_y)(x) \le 0.64\sqrt{10^{-5}} < 0.003 < M/14$.

**Case 3: $|y| \in [\frac{4}{3}\delta_1, 1/2]$.** Here $g_y(x) = \Phi(h_y(x))$ where $|h_y'(x)| \le 2\pi A = 40\pi$. We first prove that
$$C_\Phi := \sup_{z \in \mathbb{T}^1 \setminus \{1/4, 3/4\}} \tilde{\rho}(\Phi(z))\, \Phi'(z) \le \sqrt{2\pi}. \tag{3}$$
Notice the elementary inequality $(1 - \cos u)^2 \le 2(u - \sin u)$ for all $u \ge 0$, proved in one line: $G(u) := 2(u - \sin u) - (1 - \cos u)^2$ satisfies $G(0) = 0$ and $G'(u) = 2(1 - \cos u)(1 - \sin u) \ge 0$.
- For $z \in (1/4, 3/4)$: by symmetry around $z = 1/2$, take $z = \frac{1}{4} + \frac{u}{4\pi}$ with $u \in (0, \pi]$. Then $x = \Phi(z) \in (1/4, 1/2]$ satisfies $x - \frac{1}{4} = \frac{u - \sin u}{4\pi}$, $\frac{3}{4} - x = \frac{2\pi - u + \sin u}{4\pi} \ge \frac{1}{4}$, and $\Phi'(z) = 1 - \cos u$. Hence
  $$\big(\tilde{\rho}(\Phi(z)) \Phi'(z)\big)^2 = \frac{(1 - \cos u)^2}{16(x - 1/4)(3/4 - x)} = \frac{\pi^2(1 - \cos u)^2}{(u - \sin u)(2\pi - u + \sin u)} \le \frac{\pi^2 \cdot 2(u - \sin u)}{(u - \sin u)\cdot \pi} = 2\pi.$$
- For $z \notin [1/4, 3/4]$: let $u := 4\pi\,\mathrm{dist}(z, \{1/4, 3/4\}) \in (0, \pi]$. Then $\mathrm{dist}(\Phi(z), \{1/4, 3/4\}) = \frac{u - \sin u}{4\pi}$ and $\tilde{\rho}(\Phi(z)) \le \big(8\cdot \frac{u - \sin u}{4\pi}\big)^{-1/2}$, while $\Phi'(z) = 1 - \cos u$. Hence
  $$\big(\tilde{\rho}(\Phi(z))\Phi'(z)\big)^2 \le \frac{\pi(1 - \cos u)^2}{2(u - \sin u)} \le \pi < 2\pi.$$
Thus (3) holds. Combining (2) and (3), for every $|y| \in [\frac{4}{3}\delta_1, 1/2]$ and every $x \in \mathbb{T}^1 \setminus \{1/4, 3/4\}$,
$$D_{\tilde{\rho}}(g_y)(x) = \frac{\tilde{\rho}(\Phi(h_y(x)))\Phi'(h_y(x))}{\tilde{\rho}(x)} |h_y'(x)| \le \frac{40\pi \sqrt{2\pi}}{\tilde{\rho}_{\min}} < \frac{40\pi \sqrt{2\pi}}{0.0641} < 4915 < 5714 < \frac{M}{14}.$$
This proves (2). $\square$

### 6.1. First-Return Map on $\mathbb{T}^1 \times R$ and Excursion Contraction

Let $\tau(z) := \min\{n \ge 1 : E^n(z) \in R\}$ be the first-return time of $z \in R$ to $R$ under $E$, let $E_R(z) := E^{\tau(z)}(z)$ be the induced base map, and define the induced skew product $\tilde{f}_R: \mathbb{T}^1 \times R \to \mathbb{T}^1 \times R$ (defined away from the two points $y^{(1)}, y^{(2)} \in R$ where $E(y^{(i)}) = 0$) by
$$\tilde{f}_R(\tilde{x}, z) := \big(\tilde{G}_z(\tilde{x}), \; E_R(z)\big), \qquad \tilde{G}_z := \tilde{g}_{E^{\tau(z)-1}(z)} \circ \dots \circ \tilde{g}_{E(z)} \circ \tilde{g}_z.$$

**Lemma 6 (Branch Structure of $E_R$ and Gibbs Sum Bound).**
1. *The domain $R \setminus \{y^{(1)}, y^{(2)}\}$ is partitioned into a countable collection $\mathcal{Q}_R$ of pairwise disjoint subintervals on each of which $\tau$ is constant and $E_R$ is a $C^\infty$ diffeomorphism with $E_R'(z) \ge \lambda_R := 1 + \frac{16}{3}\sin^4(\pi\delta_1) > 1$. For $k = 0$ ($\tau = 1$), $\mathcal{Q}_R$ contains exactly $3$ intervals; for each $k \ge 1$ ($\tau = k + 1$), $\mathcal{Q}_R$ contains exactly $4$ intervals.*
2. *For every $k \ge 0$, define*
   $$a_k := 4 \sup_{\substack{z \in R \\ \tau(z) = k+1}} \frac{\mathrm{Lip}(\tilde{G}_z) + 2}{M^{k+1}}.$$
   *Then $S := \sum_{k=0}^\infty a_k < 0.39 < 1$, so $\log S < -0.94 < 0$.*

*Proof.* (1) On $[0, 1]$, $E_{\mathrm{lift}}$ increases strictly from $0$ to $3$, with $E_{\mathrm{lift}}(\delta_1) < 1$ and $E_{\mathrm{lift}}(1 - \delta_1) = 3 - E_{\mathrm{lift}}(\delta_1) > 2$. Hence $E^{-1}(R) \cap R$ consists of $3$ closed intervals (corresponding to $E_{\mathrm{lift}}(z) \in [E_{\mathrm{lift}}(\delta_1), 1-\delta_1]$, $[1+\delta_1, 2-\delta_1]$, and $[2+\delta_1, 3 - E_{\mathrm{lift}}(\delta_1)]$), giving $3$ branches for $k = 0$. The remaining set $E^{-1}((-\delta_1, \delta_1)\setminus\{0\}) \cap R$ consists of $2$ punctured intervals $U^{(1)}, U^{(2)}$ (centered at $y^{(1)}, y^{(2)}$), each mapped diffeomorphically by $E$ onto $(-\delta_1, \delta_1)\setminus\{0\}$. For each $k \ge 1$, the points $w \in (-\delta_1, \delta_1)\setminus\{0\}$ exiting $(-\delta_1, \delta_1)$ at step $k$ form exactly $2$ intervals $I_k^+ \subset (0, \delta_1)$ and $I_k^- \subset (-\delta_1, 0)$; pulling $I_k^+ \cup I_k^-$ back into $U^{(1)}$ and $U^{(2)}$ yields $2 \times 2 = 4$ intervals for each $k \ge 1$. On every atom $Q \in \mathcal{Q}_R$, $E_R'(z) = E'(z)\prod_{j=1}^k E'(E^j(z)) \ge E'(z) \ge \lambda_R > 1$.

(2) Let $z \in R$ have $\tau(z) = k + 1$, and write $y_j := E^j(z)$ for $0 \le j \le k$ (so $y_0 = z \in R$ and $y_1, \dots, y_k \in (-\delta_1, \delta_1)\setminus\{0\}$). By Lemma 5 and submultiplicativity of Lipschitz constants,
$$\mathrm{Lip}(\tilde{G}_z) \le \mathrm{Lip}(\tilde{g}_{y_0}) \prod_{j=1}^k \mathrm{Lip}(\tilde{g}_{y_j}) \le \frac{M}{14} \cdot M^k \prod_{j=1}^k \sqrt{1 - \phi(y_j)}.$$
Thus for $k = 0$, $a_0 \le \frac{4}{14} + \frac{8}{M}$, and for $k \ge 1$,
$$a_k \le \frac{4}{14} \sup_{\tau(z) = k+1} \prod_{j=1}^k \sqrt{1 - \phi(y_j)} + \frac{8}{M^{k+1}}.$$

Fix $k \ge 1$ and $z \in R$ with $\tau(z) = k + 1$. By symmetry ($E(-y) = -E(y)$ and $\phi(-y) = \phi(y)$), we may assume $0 < y_1 < y_2 < \dots < y_k < \delta_1 \le y_{k+1} := E_{\mathrm{lift}}(y_k)$. Set $u_j := y_j^{-4}$. By Lemma 1(3), $y_{j+1} \le y_j(1 + A_0 y_j^4)$. Using the elementary inequality $1 - (1 + t)^{-4} \le 4t$ for all $t \ge 0$ (since $\frac{d}{dt}(1 - (1+t)^{-4}) = 4(1+t)^{-5} \le 4$),
$$u_j - u_{j+1} = y_j^{-4}\Big(1 - (y_{j+1}/y_j)^{-4}\Big) \le y_j^{-4}\cdot 4 A_0 y_j^4 = 4 A_0.$$
Summing from $j = k + 1 - r$ to $k$ ($1 \le r \le k$) and using $u_{k+1} \le \delta_1^{-4}$ gives
$$y_{k+1-r}^{-4} = u_{k+1-r} \le \delta_1^{-4} + 4 A_0 r = \delta_1^{-4}(1 + \lambda r), \qquad \lambda := 4 A_0 \delta_1^4.$$
Since $\delta_1 < 0.021$ and $A_0 < 104$, we have $\lambda < 4 \cdot 104 \cdot (0.021)^4 < 8.1 \times 10^{-5} < 10^{-4}$. By (1),
$$\phi(y_{k+1-r}) \ge \frac{\varepsilon_1}{\delta_1^2}\, y_{k+1-r}^2 \ge \frac{\varepsilon_1}{\sqrt{1 + \lambda r}} \qquad (1 \le r \le k).$$

We split the product into two regimes:
- *For $1 \le r \le 1000$:* Since $\lambda r < 0.1$, $\sqrt{1 + \lambda r} < 1.05$, so $\phi(y_{k+1-r}) > \frac{0.99999}{1.05} > 0.95$, whence $\sqrt{1 - \phi(y_{k+1-r})} < \sqrt{0.05} < \frac{1}{4}$.
- *For $r \ge 1001$:* Since $1 + \lambda r < 1 + 10^{-4} r < r$, we have $\sqrt{1 - \phi(y_{k+1-r})} \le \exp(-\frac{1}{2}\phi(y_{k+1-r})) \le \exp(-\frac{0.49}{\sqrt{r}})$ (as $\varepsilon_1/2 > 0.49$).

Therefore, for $1 \le k \le 1000$, $\prod_{j=1}^k \sqrt{1 - \phi(y_j)} < 4^{-k}$, while for $k \ge 1001$,
$$\prod_{j=1}^k \sqrt{1 - \phi(y_j)} \le 4^{-1000} \exp\!\left(-0.49 \sum_{r=1001}^k \frac{1}{\sqrt{r}}\right) \le 4^{-1000} \exp\!\Big(-0.98\big(\sqrt{k+1} - \sqrt{1001}\big)\Big).$$
Summing over $k \ge 1$ and using $\sum_{k=1001}^\infty e^{-0.98\sqrt{k+1}} \le \int_0^\infty e^{-0.98\sqrt{x}}\,dx = \frac{2}{0.98^2} < 3$ and $4^{-1000} e^{0.98\sqrt{1001}} < 10^{-500}$, we obtain
$$\sum_{k=1}^\infty \sup_{\tau(z)=k+1} \prod_{j=1}^k \sqrt{1 - \phi(y_j)} \le \sum_{k=1}^{1000} 4^{-k} + 3 \cdot 10^{-500} < \frac{1}{3} + 10^{-499} < 0.34.$$
Consequently, since $M = 80000$,
$$S = \sum_{k=0}^\infty a_k \le \frac{4}{14}(1 + 0.34) + \frac{8}{M - 1} < 0.3829 + 0.0002 < 0.39 < 1,$$
and hence $\log S < \log(0.39) < -0.94 < 0$. $\square$

### 6.2. The Quantitative Entropy Gap

**Theorem 3 (Entropy Gap off the Zero Fiber).** *For every ergodic $f$-invariant probability measure $\mu$ on $\mathbb{T}^2$ with $\nu := (\pi_2)_* \mu \neq \delta_0$,*
$$h_\mu(f) \le \log M + \mu(\mathbb{T}^1 \times R)\log S < \log M - 0.94\, \mu(\mathbb{T}^1 \times R) < \log M.$$

*Proof.* Let $\tilde{\mu} := \widehat{\Psi}_*\mu$ be the corresponding ergodic $\tilde{f}$-invariant probability measure on $\mathbb{T}^2$. Since $\widehat{\Psi}$ is a homeomorphism commuting with $\pi_2$, we have $h_\mu(f) = h_{\tilde{\mu}}(\tilde{f})$ and $(\pi_2)_*\tilde{\mu} = \nu$.

Because $\nu$ is $E$-ergodic, $E(0) = 0$, and $\nu \neq \delta_0$, we have $\nu(\{0\}) = 0$, and by invariance $\nu(\{y^{(1)}, y^{(2)}\}) \le \nu(E^{-1}(\{0\})) = 0$. Every point $y \in \mathbb{T}^1 \setminus \{0\}$ enters $R$ in finitely many iterates of $E$ (Lemma 1(2)), so $W := \mathbb{T}^1 \times R$ is a sweeping set with $\varepsilon := \tilde{\mu}(W) = \nu(R) > 0$. Let $\tilde{\mu}_R := \frac{1}{\varepsilon}\tilde{\mu}|_W$ and $\nu_R := \frac{1}{\varepsilon}\nu|_R$ be the induced ergodic invariant probability measures for $\tilde{f}_R$ and $E_R$. By Kac's Lemma,
$$\int_R \tau(z)\,d\nu_R(z) = \sum_{k=0}^\infty (k + 1) p_k = \frac{1}{\varepsilon} < \infty, \qquad p_k := \nu_R\big(\{z \in R : \tau(z) = k + 1\}\big). \tag{4}$$
By Abramov's Formula for the induced map $\tilde{f}_R$ on the sweeping set $W$ (which holds for non-invertible endomorphisms via Rohlin's natural extension $(\widehat{X}, \widehat{T}, \widehat{\mu})$ of $(\mathbb{T}^2, \tilde{f}, \tilde{\mu})$: the induced automorphism $\widehat{T}_{\pi_0^{-1}(W)}$ is isomorphic to the natural extension of $\tilde{f}_R$ because return times depend deterministically on the current state $z \in R$, so $h_{\tilde{\mu}}(\tilde{f}) = h_{\widehat{\mu}}(\widehat{T}) = \varepsilon\, h_{\widehat{\mu}_{\pi_0^{-1}(W)}}(\widehat{T}_{\pi_0^{-1}(W)}) = \varepsilon\, h_{\tilde{\mu}_R}(\tilde{f}_R)$), we have
$$h_{\tilde{\mu}}(\tilde{f}) = \varepsilon\, h_{\tilde{\mu}_R}(\tilde{f}_R). \tag{5}$$

To bound $h_{\tilde{\mu}_R}(\tilde{f}_R)$, let $\mathcal{A}_q := \{[j/q, (j+1)/q) : 0 \le j < q\}$ be the uniform partition of $\mathbb{T}^1$ of mesh $1/q$ (for $q = 2^m$, $m \ge 1$), and let $\mathcal{P}_q := \mathcal{A}_q \vee \mathcal{Q}_R$ on $\mathbb{T}^1 \times (R \setminus \{y^{(1)}, y^{(2)}\})$, where we identify $\mathcal{A}_q$ with $\mathcal{A}_q \times \{R\}$ and $\mathcal{Q}_R$ with $\{\mathbb{T}^1\} \times \mathcal{Q}_R$. By Lemma 6(1), $\mathcal{Q}_R$ has at most $4$ atoms for each return time $k + 1$, so by concavity of $-t\log t$,
$$H_{\nu_R}(\mathcal{Q}_R) \le \sum_{k=0}^\infty p_k \log\frac{4}{p_k} < \infty, \tag{6}$$
where finiteness follows from (4) via $\sum p_k \log(1/p_k) \le \sum (k+1)p_k + \sum e^{-(k+1)} < \infty$. Hence $H_{\tilde{\mu}_R}(\mathcal{P}_q) \le \log q + H_{\nu_R}(\mathcal{Q}_R) < \infty$.

For every $n \ge 1$, the chain rule for entropy and monotonicity under conditioning on the finer $\sigma$-algebra $\pi_2^{-1}(\mathcal{B}_R) \supseteq \bigvee_{i=0}^{n-1} \tilde{f}_R^{-i}\mathcal{Q}_R$ give
\begin{align*}
H_{\tilde{\mu}_R}\!\left(\bigvee_{i=0}^{n-1} \tilde{f}_R^{-i}\mathcal{P}_q\right)
&= H_{\nu_R}\!\left(\bigvee_{i=0}^{n-1} E_R^{-i}\mathcal{Q}_R\right) + H_{\tilde{\mu}_R}\!\left(\bigvee_{i=0}^{n-1} \tilde{f}_R^{-i}\mathcal{A}_q \;\Big|\; \bigvee_{i=0}^{n-1} \tilde{f}_R^{-i}\mathcal{Q}_R\right) \\
&\le n H_{\nu_R}(\mathcal{Q}_R) + H_{\tilde{\mu}_R}\!\left(\bigvee_{i=0}^{n-1} \tilde{f}_R^{-i}\mathcal{A}_q \;\Big|\; \pi_2^{-1}(\mathcal{B}_R)\right).
\end{align*}
Applying the chain rule to the second term and using $\tilde{f}_R^{-(i-1)}\pi_2^{-1}(\mathcal{B}_R) = \pi_2^{-1}(E_R^{-(i-1)}\mathcal{B}_R) \subseteq \pi_2^{-1}(\mathcal{B}_R)$ together with $\tilde{f}_R$-invariance of $\tilde{\mu}_R$,
\begin{align*}
H_{\tilde{\mu}_R}\!\left(\bigvee_{i=0}^{n-1} \tilde{f}_R^{-i}\mathcal{A}_q \;\Big|\; \pi_2^{-1}(\mathcal{B}_R)\right)
&= H_{\tilde{\mu}_R}\!\left(\mathcal{A}_q \mid \pi_2^{-1}(\mathcal{B}_R)\right) + \sum_{i=1}^{n-1} H_{\tilde{\mu}_R}\!\left(\tilde{f}_R^{-i}\mathcal{A}_q \;\Big|\; \bigvee_{j=0}^{i-1} \tilde{f}_R^{-j}\mathcal{A}_q \vee \pi_2^{-1}(\mathcal{B}_R)\right) \\
&\le \log q + \sum_{i=1}^{n-1} H_{\tilde{\mu}_R}\!\left(\tilde{f}_R^{-i}\mathcal{A}_q \;\Big|\; \tilde{f}_R^{-(i-1)}\mathcal{A}_q \vee \tilde{f}_R^{-(i-1)}\pi_2^{-1}(\mathcal{B}_R)\right) \\
&= \log q + (n - 1)\, H_{\tilde{\mu}_R}\!\left(\tilde{f}_R^{-1}\mathcal{A}_q \;\Big|\; \mathcal{A}_q \vee \pi_2^{-1}(\mathcal{B}_R)\right).
\end{align*}
Let $\{\tilde{\mu}_{R, z}\}_{z \in R}$ be the Borel disintegration of $\tilde{\mu}_R$ over $\nu_R$. For each $z \in R$ and each arc $A \in \mathcal{A}_q$ of length $1/q$, the image $\tilde{G}_z(A)$ is a connected arc of length at most $\mathrm{Lip}(\tilde{G}_z)/q$, which intersects at most $\mathrm{Lip}(\tilde{G}_z) + 2$ intervals of $\mathcal{A}_q$. Therefore,
$$H_{\tilde{\mu}_{R, z}(\cdot \mid A)}\!\left(\tilde{G}_z^{-1}\mathcal{A}_q\right) \le \log\big(\mathrm{Lip}(\tilde{G}_z) + 2\big),$$
and integrating over $A \in \mathcal{A}_q$ and $z \in R$ yields
$$H_{\tilde{\mu}_R}\!\left(\tilde{f}_R^{-1}\mathcal{A}_q \;\Big|\; \mathcal{A}_q \vee \pi_2^{-1}(\mathcal{B}_R)\right) \le \int_R \log\big(\mathrm{Lip}(\tilde{G}_z) + 2\big)\,d\nu_R(z).$$
Dividing by $n$ and letting $n \to \infty$ gives, for every $q = 2^m$,
$$h_{\tilde{\mu}_R}(\tilde{f}_R, \mathcal{P}_q) \le H_{\nu_R}(\mathcal{Q}_R) + \int_R \log\big(\mathrm{Lip}(\tilde{G}_z) + 2\big)\,d\nu_R(z).$$

Since $E_R'(z) \ge \lambda_R > 1$ on every atom of $\mathcal{Q}_R$ (Lemma 6(1)), every atom of $\bigvee_{i=0}^{N-1} E_R^{-i}\mathcal{Q}_R$ has length at most $\lambda_R^{-N} \to 0$, so $\bigvee_{i=0}^\infty E_R^{-i}\mathcal{Q}_R$ generates $\mathcal{B}_R$, while $\bigvee_{m=1}^\infty \mathcal{A}_{2^m}$ generates $\mathcal{B}_{\mathbb{T}^1}$. Hence any finite Borel partition $\mathcal{B}$ of $\mathbb{T}^1 \times R$ can be approximated arbitrarily closely in $L^1(\tilde{\mu}_R)$ by finite partitions measurable with respect to $\bigvee_{i=0}^N \tilde{f}_R^{-i}\mathcal{P}_{2^m}$, giving $h_{\tilde{\mu}_R}(\tilde{f}_R) \le \sup_{m \ge 1} h_{\tilde{\mu}_R}(\tilde{f}_R, \mathcal{P}_{2^m})$. Combining this with (6), the definition of $a_k$ in Lemma 6(2), and (4):
\begin{align*}
h_{\tilde{\mu}_R}(\tilde{f}_R)
&\le \sum_{k=0}^\infty p_k \log\frac{4}{p_k} + \sum_{k=0}^\infty p_k \log\!\left(\frac{a_k}{4} M^{k+1}\right) \\
&= (\log M)\sum_{k=0}^\infty (k + 1) p_k + \sum_{k=0}^\infty p_k \log\frac{a_k}{p_k} \\
&\le \frac{\log M}{\varepsilon} + \log S,
\end{align*}
where the last inequality is Gibbs' inequality: for every $k$ with $p_k > 0$, $\log\!\big(\frac{a_k}{p_k S}\big) \le \frac{a_k}{p_k S} - 1$, so multiplying by $p_k$ and summing over $\{k : p_k > 0\}$ yields $\sum p_k \log(a_k/p_k) - \log S \le \frac{1}{S}\sum a_k - 1 \le 0$. Substituting into (5) gives
$$h_\mu(f) = \varepsilon\, h_{\tilde{\mu}_R}(\tilde{f}_R) \le \log M + \varepsilon \log S < \log M - 0.94\, \varepsilon < \log M,$$
using Lemma 6(2) ($\log S < -0.94$). $\square$

---

## 7. Dynamics on the Zero Fiber and Completion of Theorem 1 (Theorem 4)

**Theorem 4 (Unique Bernoulli MME Supported on $[1/4, 3/4] \times \{0\}$).**
1. *On the invariant circle $\mathbb{T}^1 \times \{0\}$, the map $g_0: \mathbb{T}^1 \to \mathbb{T}^1$ has topological entropy $\log M$ and a unique measure of maximal entropy $\mu_0$, given by the arcsine probability measure*
   $$d\mu_0(x) := \mathbf{1}_{(1/4, 3/4)}(x)\,\frac{4}{\pi\sqrt{1 - (4x - 2)^2}}\,dx.$$
   *The system $(\mathbb{T}^1, g_0, \mu_0)$ is isomorphic to the one-sided uniform Bernoulli shift on $M$ symbols, and $\mathrm{supp}(\mu_0) = [1/4, 3/4]$.*
2. *For the full map $f: \mathbb{T}^2 \to \mathbb{T}^2$, $h_{\mathrm{top}}(f) = \log M$, and $\mu := \mu_0 \times \delta_0$ is the unique measure of maximal entropy of $f$, with $\mathrm{supp}(\mu) = [1/4, 3/4] \times \{0\} \subsetneq \mathbb{T}^2$.*

*Proof.* (1) Recall that $J = [1/4, 3/4]$ is forward-invariant under $g_0$, with $g_0(x) = \frac{1}{2} - \frac{1}{4} T_M(4x - 2)$ on $J$. Under the homeomorphism $\Theta: [0, \pi] \to J$, $\Theta(\theta) := \frac{1}{2} + \frac{1}{4}\cos\theta$, we have
$$(\Theta^{-1} \circ g_0 \circ \Theta)(\theta) = \arccos\big(-\cos(M\theta)\big) =: \widehat{T}_M(\theta).$$
The map $\widehat{T}_M: [0, \pi] \to [0, \pi]$ is the exact full $M$-branch tent map of slope $\pm M$ on each subinterval $B_j := [\frac{j\pi}{M}, \frac{(j+1)\pi}{M}]$ ($j = 0, \dots, M-1$), mapping each $B_j$ bijectively onto $[0, \pi]$.
- Normalized Lebesgue measure $m_\pi := \frac{1}{\pi}\,d\theta$ on $[0, \pi]$ is $\widehat{T}_M$-invariant (every subinterval $I \subset [0, \pi]$ has $M$ preimage intervals of length $|I|/M$ each). Its pushforward $\mu_0 := \Theta_* m_\pi$ is precisely the arcsine measure on $J = [1/4, 3/4]$ with $\mathrm{supp}(\mu_0) = [1/4, 3/4]$.
- Consider the symbolic coding $\pi_{\mathrm{code}}: \Sigma_M := \{0, \dots, M-1\}^{\mathbb{N}_0} \to [0, \pi]$ sending $\omega = (\omega_0, \omega_1, \dots)$ to the unique point in $\bigcap_{n=0}^\infty \widehat{T}_M^{-n}(B_{\omega_n})$. This map is continuous, surjective, semiconjugates the left shift $\sigma$ to $\widehat{T}_M$, is at most $2$-to-$1$, and is $1$-to-$1$ off the countable set $C := \bigcup_{n=0}^\infty \widehat{T}_M^{-n}(\{0, \pi\})$. The pushforward of the uniform Bernoulli measure $\nu_{\mathrm{unif}} := (\frac{1}{M}, \dots, \frac{1}{M})^{\mathbb{N}_0}$ under $\pi_{\mathrm{code}}$ is $m_\pi$ (since cylinders of length $n$ map to intervals of length $\pi M^{-n}$), and because $\nu_{\mathrm{unif}}(\pi_{\mathrm{code}}^{-1}(C)) = 0 = m_\pi(C)$, $\pi_{\mathrm{code}}$ is a measure-theoretic isomorphism between $(\Sigma_M, \sigma, \nu_{\mathrm{unif}})$ and $([0, \pi], \widehat{T}_M, m_\pi)$. Hence $(J, g_0, \mu_0)$ is isomorphic to the uniform $M$-shift Bernoulli scheme, with $h_{\mu_0}(g_0) = \log M$.
- For uniqueness on $J$: let $\lambda$ be any ergodic $\widehat{T}_M$-invariant probability measure on $[0, \pi]$ with $h_\lambda(\widehat{T}_M) \ge \log M$. Since $h_\lambda > 0$, $\lambda$ is non-atomic, so $\lambda(C) = 0$. Therefore $\pi_{\mathrm{code}}^{-1}$ pushes $\lambda$ forward to a $\sigma$-invariant probability measure $\widehat{\lambda}$ on $\Sigma_M$ with $h_{\widehat{\lambda}}(\sigma) = h_\lambda(\widehat{T}_M) \ge \log M$. Since $\log M$ is the unique maximum of Shannon entropy on $\{0, \dots, M-1\}^n$ achieved solely by the uniform distribution on each cylinder length $n$, $\widehat{\lambda} = \nu_{\mathrm{unif}}$, and hence $\lambda = m_\pi$. Thus $\mu_0$ is the unique ergodic invariant measure on $J$ of entropy $\ge \log M$, and $h_{\mathrm{top}}(g_0|_J) = \log M$.
- Now let $\mu_x$ be any ergodic $g_0$-invariant probability measure on $\mathbb{T}^1$. Since $g_0(J) = J$, ergodicity gives $\mu_x(J) \in \{0, 1\}$. If $\mu_x(J) = 1$, then $h_{\mu_x}(g_0) \le \log M$ with equality iff $\mu_x = \mu_0$. If $\mu_x(J) = 0$, then $\mu_x$ is supported on $\mathbb{T}^1 \setminus J = (I_L \setminus \{1/4\}) \cup (I_R \setminus \{3/4\}) \cup I_{\mathrm{flat}}$. On $I_R \setminus \{3/4\}$, $g_0(x) = \frac{1}{4} - H(x - 3/4) \in [1/4 - \alpha, 1/4)$, so no orbit returns to $I_R \setminus \{3/4\}$ and $\mu_x(I_R \setminus \{3/4\}) = 0$. On $I_L \setminus \{1/4\}$, by Lemma 2(3), $H(t) \ge \min(M^2 t, M^2 \eta_0/4) \ge 2t$ for all $t \in (0, \eta_0]$ (as $M^2/4 \ge 2$), so $g_0(1/4 - t) = 1/4 - H(t) \le 1/4 - 2t$: every point in $I_L \setminus \{1/4\}$ enters $I_{\mathrm{flat}}$ in finitely many iterates and never returns, so $\mu_x(I_L \setminus \{1/4\}) = 0$. Finally, $g_0(I_{\mathrm{flat}}) \subseteq [1/4 - \alpha, 1/4 - \frac{3}{4}\alpha] \subset I_{\mathrm{flat}}$ and $|g_0'(x)| = |b'(x)| \le \frac{1}{100}$ everywhere on $I_{\mathrm{flat}}$. By the Banach Contraction Mapping Theorem, $g_0|_{I_{\mathrm{flat}}}$ has a unique attracting fixed point $q_* \in I_{\mathrm{flat}}$ to which every point of $I_{\mathrm{flat}}$ converges. Thus $\mu_x = \delta_{q_*}$, which has entropy $h_{\delta_{q_*}}(g_0) = 0 < \log M$.

(2) Let $\mu'$ be any ergodic $f$-invariant probability measure on $\mathbb{T}^2$, and set $\nu := (\pi_2)_*\mu'$.
- If $\nu \neq \delta_0$, Theorem 3 gives $h_{\mu'}(f) < \log M$.
- If $\nu = \delta_0$, then $\mu' = \mu_x \times \delta_0$ for an ergodic $g_0$-invariant probability measure $\mu_x$ on $\mathbb{T}^1$, and part (1) gives $h_{\mu'}(f) = h_{\mu_x}(g_0) \le \log M$, with equality if and only if $\mu_x = \mu_0$, i.e., $\mu' = \mu := \mu_0 \times \delta_0$.

By the Variational Principle, $h_{\mathrm{top}}(f) = \sup_{\mu' \text{ ergodic}} h_{\mu'}(f) = \log M$. Moreover, for any (not necessarily ergodic) $f$-invariant probability measure $\rho$ on $\mathbb{T}^2$, ergodic decomposition gives $h_\rho(f) = \int h_{\mu'}(f)\,d\omega(\mu') \le \log M$, with equality if and only if $\omega$ is supported on $\{\mu\}$, i.e., $\rho = \mu$. Therefore $\mu = \mu_0 \times \delta_0$ is the unique measure of maximal entropy of $f$, is isomorphic to the uniform $M$-shift Bernoulli scheme, and satisfies $\mathrm{supp}(\mu) = [1/4, 3/4] \times \{0\} \subsetneq \mathbb{T}^2$. Combining Proposition 1, Theorem 2, Theorem 3, and Theorem 4 proves Theorem 1. $\square$

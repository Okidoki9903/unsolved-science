# Complete Resolution of Bary-Soroker and Fehm's Question IV (`ARXM-30047`, `arXiv:1106.1310v1`, §5, p. 6)

## Target Statement

In *Open Problems in the Theory of Ample Fields* ([arXiv:1106.1310v1](https://arxiv.org/abs/1106.1310v1), catalog ID `ARXM-30047`), Lior Bary-Soroker and Arno Fehm define (Section 5, *"Virtually ample fields"*, pp. 5–6, `1106.1310v1.tex` lines 346–364):
- A field $K$ is **ample** (large) if every smooth geometrically integral $K$-curve with a $K$-rational point has infinitely many $K$-rational points.
- $K$ is **virtually ample** if some finite extension of $K$ is ample.
- $K$ is **weakly ample** if for every $K$-curve $C$ there exists a finite extension $L/K$ (depending on $C$) such that $C(L)$ is infinite.

They pose:

> **Question IV** (p. 6). *What is the relation between ample, virtually ample, and weakly ample fields? Is every weakly ample field virtually ample? Is every virtually ample field ample?*

(Following the standard Fried–Jarden convention used throughout Bary-Soroker–Fehm §§2–5, a "$K$-curve" means a geometrically integral $1$-dimensional $K$-variety; Remark 1 below shows that our field $K$ also acquires infinitely many points over a finite extension for any $1$-dimensional $K$-scheme of finite type.)

The implication $\text{ample} \implies \text{virtually ample} \implies \text{weakly ample}$ is immediate, and Srinivasan ([arXiv:1810.05184v1](https://arxiv.org/abs/1810.05184v1), Theorem 3.7; see also Johnson–Ye, [arXiv:2303.06063v2](https://arxiv.org/abs/2303.06063v2)) proved that not every virtually ample field is ample. Here we resolve the remaining open question unconditionally in the **negative**, proving that **not every weakly ample field is virtually ample** (in fact, even when every geometrically integral $K$-curve acquires infinitely many points in a *quadratic* extension of $K$), and we also include a self-contained proof of the other strict inclusion using the same lemmas, giving the complete strict hierarchy:
$$\text{ample} \;\subsetneq\; \text{virtually ample} \;\subsetneq\; \text{weakly ample}.$$

## Main Theorem

**Theorem.** There exists a countable field $K$ of characteristic $3$ such that:
1. For every geometrically integral $K$-curve $C$, there exists a quadratic extension $L/K$ such that $C(L)$ is infinite. In particular, $K$ is **weakly ample**.
2. For every finite extension $E/K$, there exists a smooth projective geometrically integral curve $B$ defined over $\mathbb{F}_3$ (of the explicit hyperelliptic form $y^2 = x^{6m+1} + 1$) such that $B(E)$ is finite and nonempty. In particular, no finite extension of $K$ is ample, so $K$ is **not virtually ample**.

## Proof

Write $k = \mathbb{F}_3$. The genus $g(X)$ of a geometrically integral curve $X$ over a field $F$ denotes the genus of the smooth projective model of its function field over an algebraic closure $\overline{F}$. We use standard properties of smooth projective curves, including Riemann–Hurwitz and extension of rational maps from smooth curves to proper curves.

### 1. Genus bound and maps from a product in characteristic $p > 0$

**Lemma 1 (Genus bound).** *Let $C \to D$ be a nonconstant morphism of smooth projective curves over an algebraically closed field $h$ of characteristic $p > 0$ with $g(D) \ge 2$. Then $g(C) \ge g(D)$.*

*Proof.* Take the largest integer $r \ge 0$ such that $h(D) \subseteq h(C)^{p^r}$ inside $h(C)$; this $r$ is finite because any nonconstant function in $h(D)$ has a positive pole order on $C$, which cannot be divisible by $p^r$ for arbitrarily large $r$. By maximality of $r$, there exists $z \in h(D) \setminus h(C)^{p^{r+1}}$, so $z$ is not a $p$-th power in $h(C)^{p^r}$. Since $[h(C)^{p^r} : h(C)^{p^{r+1}}] = p$, we have $h(C)^{p^r} = h(C)^{p^{r+1}}(z) \subseteq h(C)^{p^{r+1}} h(D)$, so $h(C)^{p^r}/h(D)$ is separable. Since Frobenius twists preserve genus, $h(C)^{p^r}$ has genus $g(C)$, and Riemann–Hurwitz gives $g(C) \ge g(D)$. $\square$

**Lemma 2 (Product lemma).** *Let $A, X, Y$ be smooth projective curves over an algebraically closed field $h$ of characteristic $p > 0$, with $g(A) \ge 2$. Every rational map $X \times Y \dashrightarrow A$ factors through one of the two projections.*

*Proof.* Restricting to the generic fiber over $X$ yields a morphism $f : Y_{h(X)} \to A_{h(X)}$, by properness of $A$ and regularity of $Y_{h(X)}$. If the image of $f$ is a point, the map factors through $X$ because $h(X)$ is algebraically closed in $h(X)(Y)$.

Assume $f$ is nonconstant. Choose a separating variable $s$ of $h(X)/h$, extend the $h$-derivation $\partial$ on $h(s)$ with $\partial s = 1$ uniquely to $h(X)$, and let $\partial$ act on $Y_{h(X)}$ solely on coefficients in $h(X)$. For every affine open $V \subset A$, $\partial$ preserves $h(X) \otimes_h \mathcal{O}_A(V)$ and its localizations, so composing $f^*$ with $\partial$ defines an $h$-derivation into $\mathcal{O}_{Y_{h(X)}}$, which by the universal property of differentials induces a global section of $(f^* \Omega^1_{A/h})^\vee \cong f^* T_{A/h}$ on $Y_{h(X)}$. Because $\deg(f^* T_{A/h}) = \deg(f)(2 - 2g(A)) < 0$, this global section vanishes.

We claim $\ker(\partial|_{h(Y)h(X)}) = h(Y)h(X)^p$. Indeed, $[h(X) : h(X)^p] = p$ (comparing degrees over $h(s)$ and $h(s)^p$), $h(X) = h(X)^p(s)$, and $s$ retains degree $p$ over $h(Y)h(X)^p$ since $\partial$ kills $h(Y)h(X)^p$ while $\partial s = 1$. Expanding in the basis $1, s, \dots, s^{p-1}$ yields the claim. Hence $f^*(h(A)) \subseteq h(Y)h(X)^p$, so the rational map factors through the Frobenius twist of $X$ (function field $h(X)^p$), and its restriction to the generic fiber over that curve remains nonconstant.

Iterating shows $f^*(h(A)) \subseteq \bigcap_{r \ge 1} h(Y) h(X)^{p^r}$. Letting $\Omega = \overline{h(Y)}$ (which is perfect), we have $\Omega \cdot h(X)^{p^r} = \Omega(X)^{p^r}$ for all $r$. A nonconstant function in $\Omega(X)$ has a positive pole order on $X_\Omega$, which cannot be divisible by $p^r$ for all $r$; thus $\bigcap_{r \ge 1} \Omega(X)^{p^r} = \Omega$. Since $h(Y)$ is algebraically closed in $h(Y)(X)$, we obtain $f^*(h(A)) \subseteq h(Y)(X) \cap \Omega = h(Y)$, so the map factors through $Y$. $\square$

For geometrically integral (possibly affine or singular) source curves $X, Y$, passing to their smooth projective models over $h$ leaves the product function field unchanged.

### 2. A single extension step

Let $F$ be a field of characteristic $3$, let $X$ be a geometrically integral $F$-curve, and let $q \in F^\times$ be a nonsquare. Put $L = F(\sqrt{q})$, $M = L(X \times_F X)$, and $F^* = M^{\langle \tau \rangle}$, where $\tau \in \mathrm{Aut}_F(M)$ acts as the nontrivial automorphism $\sqrt{q} \mapsto -\sqrt{q}$ on $L$ and swaps the two factors of $X \times X$.

- Since $\tau(\sqrt{q}) = -\sqrt{q} \neq \sqrt{q}$ in characteristic $3$, $\tau$ has order $2$, $F^* \cap L = F$, $[M : F^*] = 2$, and $M = F^*(\sqrt{q}) \cong F^* \otimes_F L$.
- Choosing an embedding $L \hookrightarrow \overline{F}$ gives $F^* \otimes_F \overline{F} \cong (F^* \otimes_F L) \otimes_L \overline{F} \cong M \otimes_L \overline{F}$, which is an integral domain because $X \times_L X$ is geometrically integral over $L$. Thus $F^*/F$ is a **regular** extension.
- $F^*/F$ is finitely generated: take a finite generating set of $M/F$ and adjoin to $F$ the coefficients of their minimal polynomials over $F^*$; $M$ (hence $F^*$) is finite over that finitely generated subfield.
- Either projection $X_L \times_L X_L \to X_L$ defines a point in $X(F^*(\sqrt{q}))$ with generic image on $X_L$, hence outside $X(L)$ (since every $L$-point has closed image).

**Lemma 3 (Preservation of points on higher-genus curves).** *Let $E/F$ be any field extension (possibly inseparable), and set $E^* = \mathrm{Frac}(E \otimes_F F^*)$. Then $E^*/E$ is regular. If $B/E$ is a smooth projective geometrically integral curve with $g(B) \ge 2$, then $B(E^*) = B(E)$ in either of the following cases:*
1. *$q$ remains nonsquare in $E$;*
2. *$g(B) > g(X)$.*

*Proof.* Regularity of $F^*/F$ implies $E \otimes_F F^*$ is a domain and $E^*/E$ is regular.
- **Case 1 ($q \notin E^{\times 2}$):** Then $E \otimes_F L \cong E(\sqrt{q})$ and $E^*(\sqrt{q}) \cong \mathrm{Frac}(E \otimes_F M) = E(\sqrt{q})(X \times X)$, with $\mathrm{Gal}(E^*(\sqrt{q})/E^*) = \langle \tau \rangle$ acting semilinearly via the nontrivial automorphism $\sigma \in \mathrm{Gal}(E(\sqrt{q})/E)$ and swapping the two factors. Any $P \in B(E^*)$ gives a $\tau$-invariant rational map $X_{E(\sqrt{q})} \times X_{E(\sqrt{q})} \dashrightarrow B_{E(\sqrt{q})}$. Extending $\sigma$ to $\tilde{\sigma} \in \mathrm{Aut}(\overline{E}/E)$, the curve $B_{\overline{E}}$ is fixed by $\tilde{\sigma}$ (since $B$ is defined over $E$). If the map were nonconstant, Lemma 2 would force it to factor through one projection over $\overline{E}$; invariance under the semilinear swap $\tau$ would force it to factor through the other projection as well. Since the two projection function fields intersect in $\overline{E}$, the map is constant.
- **Case 2 ($g(B) > g(X)$):** Over $\overline{E}$, $\overline{E} \cdot E^*$ is the function field of $X_{\overline{E}} \times X_{\overline{E}}$ (regardless of whether $q$ splits in $E$). If a point $P \in B(E^*)$ gave a nonconstant rational map, Lemma 2 would factor it through a nonconstant morphism from the smooth projective model of $X_{\overline{E}}$ (of genus $g(X)$) to $B_{\overline{E}}$ (of genus $g(B)$), contradicting Lemma 1.

In both cases, $P$ maps to a closed point of $B/E$, whose residue field is finite over $E$. Since $E$ is algebraically closed in $E^*$, $P \in B(E)$. $\square$

### 3. Construction of the tower and weak ampleness of $K$

Set $F_0 = k(t)$. Inductively, once a countable field $F_i$ finitely generated over $k$ has been constructed, enumerate all geometrically integral affine curves over $F_i$ up to isomorphism as $\{X_{ij}\}_{j \ge 0}$ (countable because finite presentations over countable $F_i$ form a countable set).

Order triples $(i, j, r) \in \mathbb{Z}_{\ge 0}^3$ by increasing $i + j + r$, and lexicographically within each total. At stage $n \ge 0$, the scheduled triple $(i, j, r)$ satisfies $i \le n$ (at least one triple precedes it for each smaller total). On the first occurrence of $(i, j)$, assign it the next monic irreducible polynomial $q_{ij}(t) \in k[t]$ (ordered by degree, then lexicographically by coefficient tuple).

Define $F_{n+1} = F_n^*$ via the single extension step applied to $(X_{ij})_{F_n}$ with $q = q_{ij}$. Set $K = \bigcup_{n \ge 0} F_n$.
- By induction, every $F_n$ is finitely generated and regular over $k(t)$, so the filtered union $K$ is countable and regular over $k(t)$.
- Every finite set of assigned irreducibles $q_{ij}(t)$ is linearly independent in $K^\times / K^{\times 2}$: any nonempty product of distinct monic irreducibles in $k[t]$ has odd valuation at each prime factor and is therefore nonsquare in $k(t)$; because $k(t)$ is algebraically closed in $K$, it remains nonsquare in $K$. By Kummer theory (characteristic $3 \neq 2$, or directly by simultaneous sign-change eigenspaces), $m$ distinct assigned irreducibles generate a multiquadratic extension of degree $2^m$ over $K$.
- Every geometrically integral $K$-curve $C$ has a dense affine open $U$ descending to a geometrically integral affine curve over some $F_i$ (by finite presentation and faithful flatness of $K/F_i$), isomorphic to some $X_{ij}$. Every repetition $(i, j, r)$ at stage $n$ produces a point in $U(F_{n+1}(\sqrt{q_{ij}})) \setminus U(F_n(\sqrt{q_{ij}}))$; these infinitely many points are pairwise distinct in $C(K(\sqrt{q_{ij}}))$. Thus $K$ is **weakly ample**.

**Remark 1 (Arbitrary $1$-dimensional $K$-schemes of finite type).** Even if "curve" is not restricted to geometrically integral curves, any $1$-dimensional $K$-scheme $C$ of finite type has an irreducible component over $\overline{K}$ whose reduced subscheme descends to a geometrically integral curve $C'$ over some finite extension $E/K$. Taking a smooth dense affine open $U \subset C'$ over $E$, the Weil restriction $R_{E/K}(U)$ is smooth and geometrically integral over the infinite field $K$ (including when $E/K$ is inseparable), hence contains a geometrically integral $K$-curve $\Gamma$ (e.g., by Bertini/hyperplane slicing over infinite $K$). Applying the property above to $\Gamma$ gives a quadratic extension $L/K$ with $\Gamma(L) \subset R_{E/K}(U)(L) = U(L \otimes_K E)$ infinite; since $L \otimes_K E$ is a finite product of finite field extensions of $K$, $C$ has infinitely many points over one of those finite extensions.

### 4. Obstruction over every finite extension $E/K$

**Lemma 4 (Finite-stage genus bound).** *For every finitely generated field $H/k$, there exists an integer $b(H) \ge 1$ such that every smooth projective geometrically integral $k$-curve $B$ of genus $g(B) > b(H)$ has finitely many $H$-points.*

*Proof.* If $H/k$ is algebraic, $H$ is finite and $b(H) = 1$ works. Otherwise let $x_1, \dots, x_d$ be a transcendence basis of $H/k$. For each $j \in \{1, \dots, d\}$, put $L_j = k(x_i : i \neq j)$, let $\overline{L_j}$ be the algebraic closure of $L_j$ inside $\overline{H}$, and let $g_j$ be the genus of the smooth projective model of $H\overline{L_j}/\overline{L_j}$ (a finitely generated field of transcendence degree $1$ over the algebraically closed field $\overline{L_j}$). Set $b(H) = \max(1, g_1, \dots, g_d)$.

Suppose $B/k$ has $g(B) > b(H)$ and admits a point $P \in B(H)$ with generic image, giving an embedding $k(B) \hookrightarrow H$. Pick a nonconstant element $v \in k(B) \subset H$; then $v$ is transcendental over $k$. There exists $j$ such that $v$ is transcendental over $L_j$: indeed, for any two subsets $I, J \subseteq \{x_1, \dots, x_d\}$ such that $v$ is algebraic over both $k(I)$ and $k(J)$, submodularity of transcendence degree gives
$$|I| + |J| = \mathrm{trdeg}_k k(I, v) + \mathrm{trdeg}_k k(J, v) \ge \mathrm{trdeg}_k k(I \cup J, v) + \mathrm{trdeg}_k k(I \cap J, v) \ge |I \cup J| + \mathrm{trdeg}_k k(I \cap J, v),$$
so $\mathrm{trdeg}_k k(I \cap J, v) \le |I \cap J|$ and $v$ is algebraic over $k(I \cap J)$; intersecting over all $j$ would make $v$ algebraic over $k$, a contradiction.

For this $j$, $v$ remains transcendental over $\overline{L_j}$, so the map $\overline{L_j} \otimes_k k(B) \to H\overline{L_j}$ is injective (a $1$-dimensional domain cannot have a nonzero prime kernel with transcendental image) and induces a nonconstant morphism from the smooth projective model of $H\overline{L_j}/\overline{L_j}$ (genus $g_j$) to $B_{\overline{L_j}}$ (genus $g(B)$), contradicting Lemma 1. Hence every $P \in B(H)$ has closed image and is defined over the algebraic closure $k_H$ of $k$ in $H$. Finally, $k_H$ is finite because every finite subextension $k'/k$ inside $k_H$ satisfies $[k' : k] = [k'(x_1, \dots, x_d) : k(x_1, \dots, x_d)] \le [H : k(x_1, \dots, x_d)]$. Therefore $B(H) = B(k_H)$ is finite. $\square$

Now let $E/K$ be an arbitrary finite extension. By the multiquadratic degree calculation, at most $\lfloor \log_2 [E : K] \rfloor$ of the assigned irreducibles $q_{ij}$ become squares in $E$. Choose $N \ge 0$ and a finite extension $E_N/F_N$ inside $E$ with $E = K E_N$ (adjoining finitely many generators of $E/K$ and the coefficients of monic equations for them). For $n \ge N$, set $E_n = E_N F_n$. Since $F_{n+1}/F_n$ is regular, $E_n \otimes_{F_n} F_{n+1}$ is a domain finite over the field $F_{n+1}$, hence is itself a field and identifies with the compositum $E_{n+1} = E_n^*$ (this holds equally when $E_N/F_N$ is inseparable).

Choose an integer $m \ge 1$ such that $3m > b(E_N)$ and $3m > g(X_{ij})$ for every one of the finitely many pairs $(i, j)$ whose assigned $q_{ij}$ becomes a square in $E$. Let $B/k$ be the smooth projective model of
$$y^2 = x^{6m+1} + 1.$$
In characteristic $3$, the derivative of $f(x) = x^{6m+1} + 1$ is $(6m+1) x^{6m} = x^{6m}$, and $f(0) = 1 \neq 0$, so $f$ is squarefree. The tame double cover $B \to \mathbb{P}^1_k$ is branched at the $6m+1$ roots of $f$ and at $\infty$, giving genus $g(B) = 3m$ by Riemann–Hurwitz. In the chart $u = 1/x$, $v = y/x^{3m+1}$, the equation is $v^2 = u + u^{6m+2}$, whose partial derivative with respect to $u$ at $(0, 0)$ is $1 \neq 0$; hence $(u, v) = (0, 0)$ is a smooth $k$-rational point at infinity.

By Lemma 4, $B(E_N)$ is finite, and the $k$-rational point at infinity makes $B(E_N)$ nonempty. At every step $n \ge N$:
- If the scheduled $q_{ij}$ remains nonsquare in $E_n$, Lemma 3 (Case 1) gives $B(E_{n+1}) = B(E_n)$.
- If $q_{ij}$ is a square in $E_n$, it is a square in $E$, so $g(X_{ij}) < 3m = g(B)$ and Lemma 3 (Case 2) gives $B(E_{n+1}) = B(E_n)$.

Because $E = \bigcup_{n \ge N} E_n$, we conclude $B(E) = B(E_N)$ is finite and nonempty. Therefore $E$ is not ample. Since $E/K$ was an arbitrary finite extension, $K$ is **not virtually ample**. $\square$

### 5. Completeness of Question IV: the other strict inclusion

Using the same lemmas, we recover Srinivasan's strict inclusion $\text{ample} \subsetneq \text{virtually ample}$ directly: start from $F_0 = k(t)$ with the single fixed nonsquare $t$, set $L_n = F_n(\sqrt{t})$, enumerate geometrically integral affine curves over $L_i$, and at stage $n$ for a scheduled curve $D/L_n$ define $F_{n+1} = L_n(D \times D^\sigma)^{\langle \tau \rangle}$, where $\sigma \in \mathrm{Gal}(L_n/F_n)$ is nontrivial and $\tau$ swaps $D$ and $D^\sigma$ semilinearly. Then $L = \bigcup_n L_n = F(\sqrt{t})$ is PAC (hence ample), while Lemma 3 (Case 1) applied to $B : y^2 = x^7 + 1$ ($g(B) = 3 > b(F_0) = 1$) gives $B(F) = B(F_0)$ finite and nonempty, so $F$ is non-ample with an ample quadratic extension. Finally, every ample field is trivially virtually ample, and if $L/F$ is a finite ample extension, then every geometrically integral $F$-curve $C$ has a closed point on its smooth locus after base change to $L$, whose finite residue extension $L'/L$ is ample (permanence of ampleness under algebraic extensions, Bary-Soroker–Fehm §2.2), yielding infinitely many $L'$-points on $C$; hence $\text{virtually ample} \implies \text{weakly ample}$.

## Computational Verification

The standalone stdlib-only script `verify.py` (`python -O -W error verify.py`, printing `ALL CHECKS PASSED`) checks finite initial certificates of the enumeration schedule, square-class independence over $\mathbb{F}_3[t]$, and the hyperelliptic obstructions $y^2 = x^{6m+1} + 1$ in exact $\mathbb{F}_3$ arithmetic. The unrestricted theorem is proved above.

## Prior-Art Audit (checked 2026-11-30)

Checked `arXiv:1106.1310v1` (lines 346–364, pp. 5–6), arXiv API, Semantic Scholar citations of `1106.1310` and `1810.05184`, Crossref, zbMATH, OpenAlex, full texts of 8 key large-field papers (`1810.05184`, `2009.02319`, `2103.06868`, `2208.02398`, `2303.06063`, `2411.03212`, `2510.00750`, `2601.17395`), author pages, GitHub, and `Okidoki9903/unsolved-science` (only two open spec audits `#1690` and `#3156`, zero solution PRs). No prior resolution of `weakly ample => virtually ample` was found.

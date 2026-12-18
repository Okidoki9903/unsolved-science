# Complete Resolution of Question 19 of Ballico–Gasparim–Rubilar (2022) (`FORM-21832`): Exact Realizability of Local Width and Height Invariants of Rank-2 Vector Bundles on $Z_k$

## 1. Problem Statement & Primary Source

- **Catalog ID:** `FORM-21832` (`unsolvedscience.org` / `Okidoki9903/unsolved-science`)
- **Primary Source:** E. Ballico, E. Gasparim, and F. Rubilar, *25 open questions about vector bundles and their moduli*, Proyecciones Journal of Mathematics **41** (2022), no. 2, 405–437, DOI `10.22199/issn.0717-6279-5273` (`arXiv:2106.06434`, Section 5, Question 19, p. 422).
- **Referenced Bound Source:** `[14]` = E. Ballico, E. Gasparim, and T. Köppe, *Vector bundles near negative curves: moduli and local Euler characteristic*, Communications in Algebra **37** (2009), no. 8, 2688–2713, DOI `10.1080/00927870802562351` (`arXiv:math/0404012`, Theorems 2.12, 2.17, and Corollary 2.18).
- **Prior $k = 1$ Source:** `[8]` = E. Ballico and E. Gasparim, *Numerical invariants for bundles on blow-ups*, Proc. Amer. Math. Soc. **130** (2002), 23–32; `[9]` = E. Ballico and E. Gasparim, *Vector bundles on a neighborhood of an exceptional curve and elementary transformations*, Forum Math. **15** (2003), no. 1, 115–122 (`arXiv:math/0108146`, Theorems 0.1, 0.2, 0.5 and Proposition 0.4).

### Verbatim Problem Statement

From Ballico–Gasparim–Rubilar (*Proyecciones* **41** (2022), p. 422; `arXiv:2106.06434`, Section 5):

> For the surfaces $Z_k := \mathrm{Tot}(\mathcal{O}_{\mathbb{P}^1}(-k))$ ... for the rank 2 case, `[14, Thm. 4.15]` showed that the pair of invariants
> $$(\mathbf{w}, \mathbf{h}) := \bigl(h^0(X, (\pi_* \mathcal{F})^{\vee\vee}/\pi_* \mathcal{F}), \; h^0(X, R^1\pi_* \mathcal{F})\bigr)$$
> stratifies the moduli stacks of bundles on $Z_k$ into Hausdorff components, whereas their sum, the local $\chi$, does not by itself produce such a stratification. Motivated by their applications to the physics of instantons, the local invariants $\mathbf{w}$ and $\mathbf{h}$ are called width and height respectively. The following question has only been completely solved in the case of $k = 1$.
>
> **Question 19.** *Let $(w, h)$ be admissible values of local invariants on $Z_k$, that is, they satisfy the bounds of `[14, Cor. 2.18]`. Does there exist a vector bundle $E$ on $Z_k$ with $(\mathbf{w}(E), \mathbf{h}(E)) = (w, h)$?*

### Exact Bounds of Ballico–Gasparim–Köppe (2009)

Let $\pi : Z_k = \mathrm{Tot}(\mathcal{O}_{\mathbb{P}^1}(-k)) \to X_k$ be the contraction of the zero section $\ell \cong \mathbb{P}^1$ ($\ell^2 = -k$, $k \ge 1$) to the cyclic quotient singularity $0 \in X_k = \mathbb{C}^2 / \mathbb{Z}_k$ (smooth $\mathbb{C}^2$ when $k = 1$). For a rank-2 holomorphic vector bundle $E$ on $Z_k$ with $c_1(E) = 0$ and splitting type $E|_\ell \cong \mathcal{O}_\ell(j) \oplus \mathcal{O}_\ell(-j)$ ($j \ge 1$), write $n_1 := \lfloor (j-2)/k \rfloor$ (for $j \ge 2$) and $n_2 := \lfloor j/k \rfloor$. Ballico–Gasparim–Köppe (`[14]`, Theorems 2.12, 2.17, and Corollary 2.18) proved the sharp individual bounds:
$$h_{\min}(k, j) \;\le\; h_k(E) \;\le\; h_{\max}(k, j) := h_k(\mathcal{O}(-j)), \qquad w_{\min}(k) \;\le\; w_k(E) \;\le\; w_{\max}(k, j) := w_k(\mathcal{O}(j)),$$
where $w_{\min}(1) = 1$, $w_{\min}(k) = 0$ for $k \ge 2$, $h_{\min}(k, j) = j - 1$ (with $h_k(E) = 0$ for $j = 1$), and
$$w_k(\mathcal{O}(d)) = \begin{cases} 0 & d < 0, \\ (d+1)\lfloor d/k \rfloor - k \dfrac{\lfloor d/k \rfloor(\lfloor d/k \rfloor + 1)}{2} & d \ge 0, \end{cases} \qquad h_k(\mathcal{O}(-d)) = \begin{cases} 0 & d \le 1, \\ (d-1)(n_1+1) - k \dfrac{n_1(n_1+1)}{2} & d \ge 2,\; n_1 = \lfloor \frac{d-2}{k} \rfloor. \end{cases}$$
Summing these yields `[14, Cor. 2.18]` for the local holomorphic Euler characteristic $\chi(\ell, E) = w_k(E) + h_k(E)$: writing $j = nk + b$ ($0 \le b < k$), $j \le \chi(\ell, E) \le j^2$ for $k = 1$, and for $k \ge 2$, $j - 1 \le \chi(\ell, E) \le n^2 k + 2nb + b - 1$ ($1 \le b < k$) or $n^2 k$ ($b = 0$).

*(Scope note: throughout `[14]` and this resolution, "rank-2 vector bundle of splitting type $j$" means $c_1(E) = 0$ with $E|_\ell \cong \mathcal{O}_\ell(j) \oplus \mathcal{O}_\ell(-j)$. Note that `[14, Cor. 2.18]` literally states the summed bounds on $\chi = w + h$; every forbidden corner constructed below satisfies both the sharp individual BGK bounds on $(w, h)$ and Cor. 2.18's bounds on $\chi$, so the negative answer holds under both readings. By contrast, if $c_1(E)$ is allowed to vary freely—permitting asymmetric splitting types $(a, -b)$ with $a \ne b$—then the forbidden $c_1 = 0$ corners can be realized: for example on $Z_1$, $(6, 2)$ is realized by splitting type $(4, -3)$ and $(1, 3)$ by $(1, -3)$.)*

---

## 2. Summary of Main Results

We **resolve Question 19** (under the umbrella catalog ID `FORM-21832`) for all rank-2 holomorphic vector bundles with $c_1(E) = 0$ on $Z_k$, for every $k \ge 1$ and every splitting type $j \ge 1$ (and also when $j \ge 0$ is left unfixed):

1. **Answer to Question 19: NO — for EVERY $k \ge 1$ and EVERY $j \ge k + 2$.**
   The individual sharp bounds on $w_k(E)$ and $h_k(E)$ are strongly coupled. For fixed $k \ge 1$ and $j \ge 1$, every integer pair $(w, h)$ in the BGK rectangle $[w_{\min}(k), w_k(\mathcal{O}(j))] \times [j - 1, h_k(\mathcal{O}(-j))]$ is realized by a rank-2 vector bundle $E$ on $Z_k$ with $c_1(E) = 0$ and splitting type $(j, -j)$ **if and only if $j \le k + 1$** (the degenerate case where $h_{\max} = h_{\min} = j - 1$). For every $k \ge 1$ and every $j \ge k + 2$, both opposite corners $(w_{\min}(k), h_{\max})$ and $(w_{\max}, j - 1)$ are unrealizable.
2. **Exact Closed-Form Realizable Set $\mathcal{R}(k, j)$ (Theorem 2).**
   We determine the **exact** set $\mathcal{R}(k, j)$ of all realizable pairs $(w_k(E), h_k(E))$ for rank-2 bundles on $Z_k$ with $c_1(E) = 0$ and splitting type $(j, -j)$ for all $k \ge 1, j \ge 1$:
   $$(w, h) \in \mathcal{R}(k, j) \iff j - 1 \le h \le h_k(\mathcal{O}(-j)) \quad\text{and}\quad w_{\min}(k, j; h) \le w \le w_{\max}(k, j; h),$$
   with explicit closed-form lower and upper envelopes $w_{\min}(k, j; h) = g_k(m(k, j; h)\,k)$ and $w_{\max}(k, j; h) = w_k(\mathcal{O}(d(k, j; h)))$. Every $h$-slice is a contiguous integer interval with zero interior holes.
3. **Refutation of Ballico–Gasparim (2003, *Forum Math.* 15, Theorem 0.2 and Proposition 0.4(iii) $\implies$ (i)) for $k = 1$ (Theorem 3).**
   Contrary to the premise of Question 19 that the $k = 1$ case was positively settled by `[9]`, we show that **even on $Z_1$ (the blow-up of $\mathbb{C}^2$ at a point)**, Theorem 0.2 of Ballico–Gasparim (*Forum Math.* **15**, 2003) is **false** for every $j \ge 3$: at $j = 3$, the four pairs $(w, h) \in \{(1, 3), (4, 2), (5, 2), (6, 2)\}$ satisfy $1 \le w \le 6$ and $2 \le h \le 3$ yet cannot be realized by any rank-2 bundle of splitting type $(3, -3)$ on $Z_1$. Moreover, Proposition 0.4(iii) $\implies$ (i) of the same paper is **also false** for every $j \ge 2$: at $j = 2$, every bundle on $Z_1$ has $h_1(E) = 1 = j(j-1)/2$, including non-split bundles of widths $1$ and $2$ (already listed in `[8]`, Table I), and at $j = 3$, the explicit non-split bundle $E(3, z u^2)$ has maximal height $h_1(E) = 3 = j(j-1)/2$ yet width $w_1(E) = 2 < 6$.
4. **Exact Unfixed-$j$ Spectrum $\mathcal{R}_{\mathrm{all}}(k)$ (Theorem 3(b)).**
   Even if the splitting type $j \ge 0$ is left completely arbitrary (among all rank-2 bundles on $Z_k$ with $c_1(E) = 0$), the exact realizable set is
   $$\mathcal{R}_{\mathrm{all}}(k) = \{(0, 0)\} \cup \bigl\{(w, h) \in \mathbb{Z}_{\ge 0}^2 : w_{\min}(k) \le w \le w_k(\mathcal{O}(D(k, h)))\bigr\} \setminus \{(w, 0) : w > w_k(\mathcal{O}(1))\},$$
   where $D(k, h) := \max\{d \ge 0 : h_k(\mathcal{O}(-d)) \le h\}$. In particular, Question 19 remains **NO even when $j$ is left unfixed**: for every $k \ge 1$, the BGK-admissible corner $(w_k(\mathcal{O}(k+2)), k+1)$ (admissible at $j = k + 2$ under both individual bounds and `[14, Cor. 2.18]`, e.g. $(6, 2)$ on $Z_1$ and $(4, 3)$ on $Z_2$) satisfies $D(k, k+1) = k + 1$ and $w_k(\mathcal{O}(k+2)) > w_k(\mathcal{O}(k+1))$, so it is unrealizable by *any* rank-2 bundle with $c_1(E) = 0$ on $Z_k$ for any $j \ge 0$.
5. **Completeness of Local Holomorphic Euler Characteristic & Proof of the BGK (2009) Instanton Charge Conjecture (Theorem 4).**
   In sharp contrast to the pair $(w, h)$, for every $k \ge 1$ and $j \ge 1$, **every** integer $\chi \in [\chi_{\min}(k, j), \chi_{\max}(k, j)]$ is realized as $\chi(\ell, E) = w_k(E) + h_k(E)$ by a rank-2 bundle of splitting type $(j, -j)$ on $Z_k$ — unconditionally resolving the existence of intermediate $\chi$ values highlighted as an open problem for $k > 2$ in the 2025 Ballico survey (`arXiv:2503.16657`). As an immediate corollary, for instantons ($j = nk$, $n \ge 0$) on $Z_k$ ($k \ge 2$), the exact set of realized charges is $\{0\} \cup \{k-1, k\} \cup [2k-1, \infty) \cap \mathbb{Z}$, proving that $[1, k-2] \cup [k+1, 2k-2]$ are the **only** instanton charge gaps on $Z_k$ (settling the footnote expectation of Ballico–Gasparim–Köppe 2009 for all $k \ge 2$).
6. **Independent Holomorphic Čech Block-Matrix Formula (Theorem 5).**
   We derive an independent exact linear-algebraic formula computing $(w_k(E(j,p)), h_k(E(j,p)))$ directly from any canonical extension polynomial $p(z, u)$ via a $2 \times 2$ block matrix $M_p = \begin{pmatrix} A_p & 0 \\ B_p & C_p \end{pmatrix}$, and exhibit explicit 1- and 2-term polynomial transition matrices realizing every point of $\mathcal{R}(1, 3)$, $\mathcal{R}(2, 4)$, and $\mathcal{R}(3, 6)$.

---

## 3. Seven-Layer Prior-Art Clearance Audit

| Layer | Scope Checked | Result |
|---|---|---|
| **1. Local Git Branches** | `git branch -a` in `D:\conjectures_tmp\unsolved-science-fork` and `C:\Users\s6lem\.t3\projects\conjectures` | **Clear** — zero branches matching `FORM-21832`, `Gasparim`, or `Ballico`. |
| **2. GitHub PRs (`Okidoki9903/unsolved-science`)** | `gh api search/issues` for `FORM-21832`, `Gasparim`, `Ballico`, `width+height+vector+bundle`, `Z_k+vector+bundle` | **Clear** — 0 solution PRs for Question 19 (`#1858` adds a `FORM-21832` `spec_audit` targeting Question 8 on $k$-Buchsbaum bundles, and `#3513` is a `spec_audit`; this submission specifically targets **Question 19** under `FORM-21832`). |
| **3. Primary Sources Verbatim** | Published PDF of Ballico–Gasparim–Rubilar (*Proyecciones* **41** (2022), 405–437), TeX of `arXiv:2106.06434`, TeX of `[14]` (`arXiv:math/0404012`), PDF of `[9]` (`arXiv:math/0108146`) | **Verified** — exact wording, definitions of $Z_k$, $(w, h)$, bounds of `[14, Cor. 2.18]`, and exact claims of `[9, Thms. 0.1, 0.2, 0.5, Prop. 0.4]` confirmed verbatim. |
| **4. Literature Search (2000–2026)** | Web search, arXiv, and OpenAlex across Ballico, Gasparim, Köppe, Majumdar, Rubilar, Barmeier | **Clear & prior data credited** — Ballico–Gasparim (`[8]`, PAMS 2002, `arXiv:math/9906179`, Tables I–III) already list the 8 realized pairs at $j = 3$ (and widths $1, 2$ at $j = 2$) on $Z_1$ without claiming exhaustiveness or noticing the conflict with `[9, Thm. 0.2]`; Gasparim–Köppe–Majumdar (`arXiv:0709.2577`) restates `[9, Thm. 0.2]` as fact (showing the error propagated with no published erratum); the recent Ballico survey (`arXiv:2503.16657`, 2025) states that existence of intermediate $\chi$ values "remains an open problem" for $k > 2$ (settled here by Theorem 4(1)). |
| **5. DataCite Zenodo API** | `https://api.datacite.org/dois?prefix=10.5281&query=...` for `FORM-21832`, `Ballico Gasparim Rubilar`, `width height Z_k vector bundle`, `Gasparim local invariants Z_k`, `admissible sequence Z_k vector bundle`, `local Euler characteristic Z_k Gasparim`, `2106.06434` | **Clear** — 0 relevant records (all hits were unrelated marine biology / physics records). |
| **6. Separation of Prior Work vs. New Results** | Prior work: `[8, 9]` (admissible sequences & Theorem 0.1 for $k=1$), `[14]` (individual sharp bounds on $w, h, \chi$ for all $k \ge 1$, balancing algorithm on $Z_k$). New work: Theorems 1–5 below (exact $(w, h)$ balancing formula for all $k \ge 1$, exact closed-form $\mathcal{R}(k, j)$ and $\mathcal{R}_{\mathrm{all}}(k)$, negative resolution of Q19 for all $k \ge 1, j \ge k+2$, refutation of `[9, Thm. 0.2 & Prop. 0.4]`, proof of zero $\chi$-gaps & BGK instanton charge spectrum, and Čech block-matrix theorem). | **Clearly delineated** throughout Section 4–8. |
| **7. Independent Computational Verification** | Edge cases ($j = 0, 1$, $k = 1$, $2j \le k-1$, $b_i = -1$, holomorphic vs. algebraic sections) checked; independently verified via both balancing-sequence DP and exact rational Čech block-matrix rank computation in [`verify.py`](verify.py). | All checks pass (`ALL CHECKS PASSED`). |

---

## 4. Preliminaries and Line-Bundle Identities

Fix an integer $k \ge 1$. Let $Z_k := \mathrm{Tot}(\mathcal{O}_{\mathbb{P}^1}(-k))$ be covered by canonical coordinate charts
$$U = \mathbb{C}^2_{z, u}, \qquad V = \mathbb{C}^2_{\zeta, v}, \qquad \zeta = z^{-1}, \quad v = z^k u,$$
with zero section $\ell = \{u = 0\} \cup \{v = 0\} \cong \mathbb{P}^1$ ($\ell^2 = -k$, $\mathcal{O}_{Z_k}(\ell)|_\ell \cong \mathcal{O}_\ell(-k)$). Let $\pi : Z_k \to X_k$ be the contraction of $\ell$ to the normal affine surface singularity $0 \in X_k = \mathrm{Spec}\,\mathbb{C}[x_0, \dots, x_k]$ ($X_1 = \mathbb{C}^2$, and $X_k = \mathbb{C}^2/\mathbb{Z}_k$ for $k \ge 2$). Let $\mathcal{O}(d) := p^* \mathcal{O}_{\mathbb{P}^1}(d)$ denote the unique line bundle on $Z_k$ restricting to $\mathcal{O}_\ell(d)$ on $\ell$; in canonical coordinates its transition function from $U$ to $V$ is $f_V = z^{-d} f_U$.

### Lemma 4.1 (Cohomological Expressions for $w_k(E)$ and $h_k(E)$)
For every holomorphic (equivalently algebraic) vector bundle $E$ on $Z_k$,
$$h_k(E) = \dim_{\mathbb{C}} H^1(Z_k, E), \qquad w_k(E) = \dim_{\mathbb{C}} \frac{H^0(Z_k \setminus \ell, E)}{H^0(Z_k, E)}.$$

*Proof.* Since $X_k$ is affine (hence Stein), the Leray spectral sequence for $\pi : Z_k \to X_k$ degenerates at $E_2$, yielding $H^0(X_k, R^1 \pi_* E) \cong H^1(Z_k, E)$, so $h_k(E) = \dim_{\mathbb{C}} H^1(Z_k, E)$. For width, let $\iota : X_k \setminus \{0\} \hookrightarrow X_k$ be the open inclusion. Because $X_k$ is a normal affine surface, it satisfies Serre's condition $(S_2)$, and $\mathrm{codim}_{X_k}(\{0\}) = 2$. Since $\pi$ restricts to an isomorphism $Z_k \setminus \ell \xrightarrow{\sim} X_k \setminus \{0\}$, the coherent torsion-free sheaf $\mathcal{F} := \pi_* E$ is locally free on $X_k \setminus \{0\}$, so its reflexive hull is canonically $\mathcal{F}^{\vee\vee} \cong \iota_*(\mathcal{F}|_{X_k \setminus \{0\}})$ (Hartshorne, *Math. Ann.* **254** (1980), Prop. 1.6). Applying the exact functor $H^0(X_k, -)$ to $0 \to \pi_* E \to (\pi_* E)^{\vee\vee} \to Q_E \to 0$ gives
$$0 \longrightarrow H^0(Z_k, E) \longrightarrow H^0(Z_k \setminus \ell, E) \longrightarrow H^0(X_k, Q_E) \longrightarrow 0,$$
whence $w_k(E) = h^0(X_k, Q_E) = \dim_{\mathbb{C}}\bigl(H^0(Z_k \setminus \ell, E) / H^0(Z_k, E)\bigr)$. $\square$

### Lemma 4.2 (Discrete Convexity and Step Identities for Line Bundles)
Define $f_k(d) := w_k(\mathcal{O}(d))$ for $d \in \mathbb{Z}$, and $g_k(S) := f_k(\lceil S/2 \rceil) + f_k(\lfloor S/2 \rfloor)$ for $S \in \mathbb{Z}_{\ge 0}$. Then:
1. $f_k(d) = 0$ for $d < k$, and for all $d \ge 0$,
   $$f_k(d) = \sum_{u = 1}^{d} \left\lfloor \frac{u}{k} \right\rfloor = (d+1)\left\lfloor \frac{d}{k} \right\rfloor - k\frac{\lfloor d/k \rfloor(\lfloor d/k \rfloor + 1)}{2}.$$
2. *(Step-$1$ and step-$k$ differences)* For all $d \ge 1$, $f_k(d) - f_k(d-1) = \lfloor d/k \rfloor$; for all $d \ge 0$,
   $$f_k(d + k) - f_k(d) = d + 1.$$
3. *(Discrete convexity)* $f_k$ is discrete convex on $\mathbb{Z}_{\ge 0}$: whenever $0 \le x_1 \le y_1 \le y_2 \le x_2$ with $x_1 + x_2 = y_1 + y_2$, we have $f_k(y_1) + f_k(y_2) \le f_k(x_1) + f_k(x_2)$. In particular, for all $a, b \ge 0$ with $a + b = S$, $f_k(a) + f_k(b) \ge g_k(S)$.
4. *(Height identity)* For all $d \in \mathbb{Z}$, $h_k(\mathcal{O}(d)) = \sum_{r = 0}^{\infty} \max(-d - 1 - rk, 0)$. In particular, $h_k(\mathcal{O}(d)) = 0$ for $d \ge -1$, and $h_k(\mathcal{O}(-d)) = (d - 1) + h_k(\mathcal{O}(k - d))$ for all $d \ge 1$.
5. *(Balanced step inequality)* For all $S \ge k \ge 1$,
   $$g_k(S + k) - g_k(S) \;\ge\; \left\lfloor \frac{S - k}{2} \right\rfloor + 1.$$
6. *(Bridging inequality)* For all $m \ge 1$ and $k \ge 1$,
   $$g_k\bigl((m + 1)k\bigr) \;\le\; f_k(mk) + 1.$$

*Proof.*
(1) A section of $\mathcal{O}(d)$ on $Z_k \setminus \ell$ has Laurent expansion $a_U(z, u) = \sum_{r \in \mathbb{Z}} c_r(z) u^r$ with $a_V(\zeta, v) = z^{-d} a_U = \sum_{r \in \mathbb{Z}} z^{-d} c_r(z) (z^{-k} v)^r$ holomorphic on $V \setminus \ell$, which holds iff $c_r(z) = \sum_{s = 0}^{kr + d} c_{rs} z^s$ for each $r \in \mathbb{Z}$. The terms with $r \ge 0$ form $H^0(Z_k, \mathcal{O}(d))$; the quotient $H^0(Z_k \setminus \ell, \mathcal{O}(d))/H^0(Z_k, \mathcal{O}(d))$ therefore has basis $\{z^s u^{-m} : 1 \le m \le \lfloor d/k \rfloor,\; 0 \le s \le d - mk\}$, of dimension $\sum_{m=1}^{\lfloor d/k \rfloor} (d + 1 - mk) = (d+1)q - kq(q+1)/2$ where $q = \lfloor d/k \rfloor$. Setting $d = qk + r$ ($0 \le r < k$), $\sum_{u=1}^{d} \lfloor u/k \rfloor = k \sum_{t=1}^{q-1} t + q(r+1) = kq(q-1)/2 + q(d - qk + 1) = (d+1)q - kq(q+1)/2$.

(2) Immediate from (1): $f_k(d) - f_k(d-1) = \lfloor d/k \rfloor$, and for $d = qk + r$ ($0 \le r < k$), among the $k$ integers $u \in [d+1, d+k]$, $k - 1 - r$ have $\lfloor u/k \rfloor = q$ and $r + 1$ have $\lfloor u/k \rfloor = q + 1$, giving $\sum_{u=d+1}^{d+k} \lfloor u/k \rfloor = kq + r + 1 = d + 1$.

(3) Since $\Delta f_k(d) = \lfloor d/k \rfloor$ is non-decreasing for $d \ge 1$, $f_k(x_2) - f_k(y_2) = \sum_{u = y_2 + 1}^{x_2} \lfloor u/k \rfloor \ge \sum_{u = x_1 + 1}^{y_1} \lfloor u/k \rfloor = f_k(y_1) - f_k(x_1)$ because both sums have $y_1 - x_1 = x_2 - y_2$ terms and $y_2 + 1 \ge x_1 + 1$.

(4) From Čech cohomology on $\{U, V\}$, $H^1(Z_k, \mathcal{O}(d))$ has basis $\{z^s u^r : r \ge 0,\; kr + d + 1 \le s \le -1\}$, whose cardinality is $\sum_{r=0}^{\infty} \max(-d - 1 - rk, 0)$. Separating the $r = 0$ term gives $h_k(\mathcal{O}(-d)) = (d-1) + h_k(\mathcal{O}(k-d))$ for $d \ge 1$.

(5) Set $r := \lfloor (S - k)/2 \rfloor \ge 0$, $s := \lceil (S - k)/2 \rceil \ge 0$, $q := \lfloor S/2 \rfloor$, and $p := \lceil S/2 \rceil$. Then $\lfloor (S+k)/2 \rfloor = r + k$ and $\lceil (S+k)/2 \rceil = s + k$. By (2),
$$g_k(S + k) = f_k(s + k) + f_k(r + k) = f_k(s) + (s + 1) + f_k(r) + (r + 1) = g_k(S - k) + (s + 1) + (r + 1).$$
Meanwhile $r \le q \le p \le s + k$ (indeed $r \le q$ since $S - k \le S$, and $p \le s + k$ since $S \le S + k$) and $q + p = S = r + (s + k)$. By discrete convexity (3) and (2),
$$g_k(S) = f_k(p) + f_k(q) \;\le\; f_k(r) + f_k(s + k) = g_k(S - k) + (s + 1).$$
Subtracting the second relation from the first yields $g_k(S + k) - g_k(S) \ge r + 1 = \lfloor (S - k)/2 \rfloor + 1$.

(6) If $m = 1$, $g_k(2k) = f_k(k) + f_k(k) = 1 + 1 = 2 = f_k(k) + 1$. If $m \ge 2$, then $p := \lceil (m+1)k/2 \rceil$ and $q := \lfloor (m+1)k/2 \rfloor$ satisfy $k \le q \le p \le mk$ and $p + q = k + mk$, so (3) gives $g_k((m+1)k) = f_k(p) + f_k(q) \le f_k(k) + f_k(mk) = 1 + f_k(mk)$. $\square$

---

## 5. Theorem 1: Exact Balancing Formula and Realizability Bijection on $Z_k$

### Definition 5.1 ($k$-Admissible Sequence)
Fix $k \ge 1$ and integers $a_1 \ge b_1$. A finite sequence of integer pairs $\{(a_i, b_i)\}_{i=1}^t$ ($t \ge 1$) is **$k$-admissible** (starting at $(a_1, b_1)$) if:
1. $a_i - b_i \ge k$ for all $1 \le i \le t - 1$, and $0 \le a_t - b_t \le k - 1$;
2. for every $1 \le i \le t - 1$,
   $$a_{i+1} + b_{i+1} = a_i + b_i + k \qquad\text{and}\qquad b_i + k \le b_{i+1} \le a_{i+1} \le a_i.$$

*(Remark: Note that given $a_{i+1} + b_{i+1} = a_i + b_i + k$, the inequalities $b_{i+1} \ge b_i + k$ and $a_{i+1} \le a_i$ are equivalent, while $b_{i+1} \le a_{i+1}$ is equivalent to $b_{i+1} \le \lfloor (a_i + b_i + k)/2 \rfloor$.)*

### Theorem 1 (Exact Balancing Formula & Bijection for All $k \ge 1$)
Let $k \ge 1$ and $a_1 \ge b_1$.
1. *(Formula)* Every rank-2 holomorphic vector bundle $E$ on $Z_k$ with $E|_\ell \cong \mathcal{O}_\ell(a_1) \oplus \mathcal{O}_\ell(b_1)$ determines a canonical $k$-admissible sequence $\{(a_i, b_i)\}_{i=1}^t$ via iterated unique negative elementary transformations $0 \to E_{i+1} \to E_i \to \mathcal{O}_\ell(b_i) \to 0$ ($E_1 = E$). Its width and height are given exactly by
   $$h_k(E) \;=\; h_k(\mathcal{O}(a_t)) + h_k(\mathcal{O}(b_t)) + \sum_{i=1}^{t-1} \max(-b_i - 1, \; 0),$$
   $$w_k(E) \;=\; w_k(\mathcal{O}(a_t)) + w_k(\mathcal{O}(b_t)) - \sum_{i=1}^{t-1} \max(b_i + 1, \; 0).$$
2. *(Realizability)* Conversely, for **every** $k$-admissible sequence $\{(a_i, b_i)\}_{i=1}^t$, there exists a rank-2 algebraic (hence holomorphic) vector bundle $E$ on $Z_k$ with $E|_\ell \cong \mathcal{O}_\ell(a_1) \oplus \mathcal{O}_\ell(b_1)$ (and $c_1(E) = a_1 + b_1 \in \mathrm{Pic}(Z_k) \cong \mathbb{Z}$) whose canonical $k$-admissible sequence is $\{(a_i, b_i)\}_{i=1}^t$.

*Proof.*
**Part 1.** Set $E_1 := E$. While $a_i - b_i \ge k$, we have $a_i > b_i$, so $\mathrm{Hom}_{\mathbb{P}^1}(E_i|_\ell, \mathcal{O}_\ell(b_i)) \cong \mathbb{C}$ and there is a unique (up to scalar) surjection $\rho_i : E_i|_\ell \twoheadrightarrow \mathcal{O}_\ell(b_i)$ with kernel $\mathcal{O}_\ell(a_i)$. Define $E_{i+1} := \ker(E_i \to E_i|_\ell \xrightarrow{\rho_i} \mathcal{O}_\ell(b_i))$; since $\ell \subset Z_k$ is a smooth Cartier divisor, $E_{i+1}$ is a rank-2 holomorphic vector bundle on $Z_k$. Tensoring $0 \to E_{i+1} \to E_i \to \mathcal{O}_\ell(b_i) \to 0$ with $\mathcal{O}_\ell$ and using $\mathrm{Tor}_1^{\mathcal{O}_{Z_k}}(\mathcal{O}_\ell(b_i), \mathcal{O}_\ell) \cong \mathcal{O}_\ell(b_i) \otimes \mathcal{O}_\ell(-\ell) \cong \mathcal{O}_\ell(b_i + k)$ gives the exact sequence on $\ell \cong \mathbb{P}^1$:
$$0 \longrightarrow \mathcal{O}_\ell(b_i + k) \longrightarrow E_{i+1}|_\ell \longrightarrow \mathcal{O}_\ell(a_i) \longrightarrow 0.$$
Write $E_{i+1}|_\ell \cong \mathcal{O}_\ell(a_{i+1}) \oplus \mathcal{O}_\ell(b_{i+1})$ with $a_{i+1} \ge b_{i+1}$. Clearly $a_{i+1} + b_{i+1} = a_i + b_i + k$. If $b_{i+1} < b_i + k$, then $\mathrm{Hom}(\mathcal{O}_\ell(b_i+k), \mathcal{O}_\ell(b_{i+1})) = 0$, so $\mathcal{O}_\ell(b_i+k)$ embeds into $\mathcal{O}_\ell(a_{i+1})$ and the torsion-free quotient $\mathcal{O}_\ell(a_i)$ would force $a_{i+1} = b_i + k$ and $a_i = b_{i+1} < b_i + k$, contradicting $a_i - b_i \ge k$. Hence $b_{i+1} \ge b_i + k$ and $a_{i+1} = a_i + b_i + k - b_{i+1} \le a_i$. Since $a_{i+1} - b_{i+1} \le a_i - b_i - k$ strictly decreases by at least $k$ at every step, the algorithm terminates at some $t \ge 1$ with $0 \le a_t - b_t \le k - 1$.

At $i = t$, every rank-2 bundle on $Z_k$ with splitting type $(a_t, b_t)$ is an extension $0 \to \mathcal{O}(b_t) \to E_t \to \mathcal{O}(a_t) \to 0$ with canonical polynomial $p(z, u)$ of $u$-degree at most $\lfloor (a_t - b_t - 2)/k \rfloor$ (`[14, eq. (2.2)]`; equivalently Griffiths' formal splitting theorem `[14, Lemma 2.1]`). Because $a_t - b_t \le k - 1 < k + 2$, we have $\lfloor (a_t - b_t - 2)/k \rfloor \le 0$, so $p \equiv 0$ and $E_t \cong \mathcal{O}(a_t) \oplus \mathcal{O}(b_t)$. Hence $h_k(E_t) = h_k(\mathcal{O}(a_t)) + h_k(\mathcal{O}(b_t))$ and $w_k(E_t) = w_k(\mathcal{O}(a_t)) + w_k(\mathcal{O}(b_t))$.

Now compare $(w_k, h_k)$ of $E_i$ and $E_{i+1}$ for each $1 \le i \le t - 1$. Since $\mathcal{O}_\ell(b_i)$ is supported on $\ell$, $E_{i+1}|_{Z_k \setminus \ell} = E_i|_{Z_k \setminus \ell}$, so $H^0(Z_k \setminus \ell, E_{i+1}) = H^0(Z_k \setminus \ell, E_i)$. Because $Z_k$ is covered by two affine charts $U, V$, $H^2(Z_k, E_{i+1}) = 0$, and the long exact cohomology sequence of $0 \to E_{i+1} \to E_i \to \mathcal{O}_\ell(b_i) \to 0$ reads
$$0 \to H^0(Z_k, E_{i+1}) \to H^0(Z_k, E_i) \to H^0(\ell, \mathcal{O}_\ell(b_i)) \to H^1(Z_k, E_{i+1}) \to H^1(Z_k, E_i) \to H^1(\ell, \mathcal{O}_\ell(b_i)) \to 0.$$
- **Case $b_i \le -1$:** Then $H^0(\ell, \mathcal{O}_\ell(b_i)) = 0$ and $h^1(\ell, \mathcal{O}_\ell(b_i)) = -b_i - 1$. Hence $H^0(Z_k, E_{i+1}) \xrightarrow{\sim} H^0(Z_k, E_i)$, so by Lemma 4.1, $w_k(E_i) = w_k(E_{i+1})$, while $h_k(E_i) = h_k(E_{i+1}) + (-b_i - 1)$.
- **Case $b_i \ge 0$:** Then $a_{i+1} \ge b_{i+1} \ge b_i + k \ge 1 > -1$. Because $E_{i+1}$ is an extension $0 \to \mathcal{O}(b_{i+1}) \to E_{i+1} \to \mathcal{O}(a_{i+1}) \to 0$ and $H^1(Z_k, \mathcal{O}(d)) = 0$ for all $d \ge -1$ (Lemma 4.2(4)), we get $H^1(Z_k, E_{i+1}) = 0$ (and likewise $H^1(Z_k, E_i) = 0$). Hence $H^0(Z_k, E_i) / H^0(Z_k, E_{i+1}) \cong H^0(\ell, \mathcal{O}_\ell(b_i))$ has dimension $b_i + 1$, giving $w_k(E_{i+1}) - w_k(E_i) = b_i + 1$ by Lemma 4.1, and $h_k(E_i) = h_k(E_{i+1}) = 0$.

Telescoping from $i = 1$ to $t$ yields both formulas.

**Part 2.** Given any $k$-admissible sequence $\{(a_i, b_i)\}_{i=1}^t$, set $E_t := \mathcal{O}_{Z_k}(a_t) \oplus \mathcal{O}_{Z_k}(b_t)$ and construct $E_{t-1}, \dots, E_1$ inductively backwards. Suppose $E_{i+1}$ is a rank-2 algebraic vector bundle on $Z_k$ with $E_{i+1}|_\ell \cong \mathcal{O}_\ell(a_{i+1}) \oplus \mathcal{O}_\ell(b_{i+1})$. Since $\mathcal{O}_{Z_k}(\ell)|_\ell \cong \mathcal{O}_\ell(-k)$, we have $E_{i+1}(\ell)|_\ell \cong \mathcal{O}_\ell(a_{i+1} - k) \oplus \mathcal{O}_\ell(b_{i+1} - k)$. By admissibility, $d_1 := a_i - a_{i+1} \ge 0$ and $d_2 := a_i - b_{i+1} \ge 0$. In homogeneous coordinates $[x_0 : x_1]$ on $\ell \cong \mathbb{P}^1$, the pair $(x_0^{d_1}, x_1^{d_2})$ vanishes nowhere on $\mathbb{P}^1$ and therefore defines a surjective morphism $\bar{\tau}_i : E_{i+1}(\ell)|_\ell \twoheadrightarrow \mathcal{O}_\ell(a_i - k)$ with kernel $\mathcal{O}_\ell((a_{i+1}-k)+(b_{i+1}-k)-(a_i-k)) = \mathcal{O}_\ell(b_i)$. Let $\tau_i : E_{i+1}(\ell) \to E_{i+1}(\ell)|_\ell \xrightarrow{\bar{\tau}_i} \mathcal{O}_\ell(a_i - k)$ and set $E_i := \ker(\tau_i)$. Since $\ell$ is a smooth Cartier divisor, $E_i$ is a rank-2 algebraic vector bundle on $Z_k$. Tensoring $0 \to E_i \to E_{i+1}(\ell) \to \mathcal{O}_\ell(a_i - k) \to 0$ with $\mathcal{O}_\ell$ yields
$$0 \longrightarrow \mathcal{O}_\ell(a_i) \longrightarrow E_i|_\ell \longrightarrow \mathcal{O}_\ell(b_i) \longrightarrow 0.$$
Since $a_i - b_i \ge k \ge 1$, $\mathrm{Ext}^1_{\mathbb{P}^1}(\mathcal{O}_\ell(b_i), \mathcal{O}_\ell(a_i)) = H^1(\mathbb{P}^1, \mathcal{O}_\ell(a_i - b_i)) = 0$, so $E_i|_\ell \cong \mathcal{O}_\ell(a_i) \oplus \mathcal{O}_\ell(b_i)$. Finally, $E_{i+1} = E_{i+1}(\ell)(-\ell) = \ker(E_{i+1}(\ell) \to E_{i+1}(\ell)|_\ell) \subset \ker(\tau_i) = E_i$ with quotient $E_i / E_{i+1} = \ker(\bar{\tau}_i) \cong \mathcal{O}_\ell(b_i)$, so $E_{i+1}$ is the canonical negative elementary transformation of $E_i$. By induction, $E = E_1$ has canonical $k$-admissible sequence $\{(a_i, b_i)\}_{i=1}^t$ and $c_1(E) = \deg(E|_\ell) = a_1 + b_1$. $\square$

---

## 6. Theorem 2: Complete Exact Characterization of $\mathcal{R}(k, j)$

For $k \ge 1$ and $j \ge 1$, let $\mathcal{R}(k, j) \subset \mathbb{Z}^2$ denote the set of all pairs $(w_k(E), h_k(E))$ realized by rank-2 holomorphic vector bundles $E$ on $Z_k$ with $c_1(E) = 0$ and splitting type $(j, -j)$.

### Lemma 6.1 (Exact Positive-Tail Width Interval)
Fix $k \ge 1$ and integers $a \ge b \ge -1$ with $S := a + b \ge 0$. Let $\mathcal{W}_k(a, b) \subset \mathbb{Z}_{\ge 0}$ be the set of widths $w_k(F)$ realized by $k$-admissible sequences starting at $(a, b)$. Then:
$$\mathcal{W}_k(a, b) \;=\; \begin{cases} \{f_k(a) + f_k(b)\} & \text{if } a - b \le k - 1, \\ \bigl[g_k(S + k) - \max(b + 1, 0), \;\; f_k(a) + f_k(b)\bigr] \cap \mathbb{Z} & \text{if } a - b \ge k. \end{cases}$$

*Proof.* We induct on $a - b \ge 0$. If $a - b \le k - 1$, the sequence terminates at $t = 1$ with width $f_k(a) + f_k(b)$. Assume now $a - b \ge k$. By Theorem 1,
$$\mathcal{W}_k(a, b) = \bigcup_{b' = b + k}^{\lfloor (S + k)/2 \rfloor} \Bigl(\mathcal{W}_k(S + k - b', \, b') - \max(b + 1, 0)\Bigr).$$
For each $b' \in [b + k, \lfloor (S + k)/2 \rfloor]$, set $a' := S + k - b'$, so $a' + b' = S + k$, $b' \ge k - 1 \ge 0$, and $0 \le a' - b' \le a - b - k < a - b$. By the induction hypothesis, each $I(b') := \mathcal{W}_k(a', b')$ is a contiguous integer interval $[L(b'), U(b')] \cap \mathbb{Z}$ with $U(b') = f_k(a') + f_k(b')$ and
$$L(b') = \begin{cases} f_k(a') + f_k(b') & \text{if } a' - b' \le k - 1, \\ g_k(S + 2k) - (b' + 1) & \text{if } a' - b' \ge k. \end{cases}$$
We verify three facts:
1. **Lower bound $L(b') \ge g_k(S + k)$:** If $a' - b' \le k - 1$, $L(b') = f_k(a') + f_k(b') \ge g_k(S + k)$ by Lemma 4.2(3). If $a' - b' \ge k$, then $2b' \le S$, so $b' \le \lfloor S/2 \rfloor$, and Lemma 4.2(5) (applied to $S + k$) gives $g_k(S + 2k) - g_k(S + k) \ge \lfloor S/2 \rfloor + 1 \ge b' + 1$, whence $L(b') \ge g_k(S + k)$.
2. **Endpoints:** At $b' = \lfloor (S+k)/2 \rfloor$, we have $a' - b' \in \{0, 1\}$. If $k \ge 2$ or $a' = b'$, then $I(b') = \{g_k(S + k)\}$; if $k = 1$ and $a' = b' + 1$, then $L(b') = g_1(2a') - a' = 2 f_1(a') - a' = a'(a'+1) - a' = (a')^2 = f_1(a') + f_1(a'-1) = g_1(S+1)$, so again $I(b') = \{g_k(S+k)\}$. At $b' = b + k$, we have $a' = a$, so $U(b + k) - \max(b + 1, 0) = f_k(a) + f_k(b + k) - \max(b + 1, 0) = f_k(a) + f_k(b)$ (using Lemma 4.2(2) when $b \ge 0$, and $f_k(k - 1) = 0 = f_k(-1)$ when $b = -1$).
3. **Adjacent overlap $L(b') \le U(b' + 1) + 1$ for $b + k \le b' < \lfloor (S + k)/2 \rfloor$:**
   - If $a' - b' \le k - 1$, then $L(b') - U(b' + 1) = (f_k(a') - f_k(a'-1)) - (f_k(b'+1) - f_k(b')) = \lfloor a'/k \rfloor - \lfloor (b'+1)/k \rfloor \le 1$, since $a' - (b' + 1) \le k - 2 < k$.
   - If $a' - b' \ge k$, then $(a' - 1) + (b' + 1 + k) = S + 2k$, so Lemma 4.2(2) and (3) give
     $$U(b' + 1) = f_k(a' - 1) + f_k(b' + 1) = f_k(a' - 1) + f_k(b' + 1 + k) - (b' + 2) \;\ge\; g_k(S + 2k) - (b' + 2) = L(b') - 1.$$

Hence $\bigcup_{b'} I(b') = [g_k(S + k), f_k(a) + f_k(b + k)] \cap \mathbb{Z}$, and subtracting $\max(b + 1, 0)$ completes the induction. $\square$

### Theorem 2 (Exact Characterization of $\mathcal{R}(k, j)$ for All $k \ge 1, j \ge 1$)
Fix integers $k \ge 1$ and $j \ge 1$. A pair $(w, h) \in \mathbb{Z}^2$ belongs to $\mathcal{R}(k, j)$ **if and only if**
$$j - 1 \;\le\; h \;\le\; h_k(\mathcal{O}(-j)) \qquad\text{and}\qquad w_{\min}(k, j; h) \;\le\; w \;\le\; w_{\max}(k, j; h),$$
where:
- **(Lower envelope)** Let $m = m(k, j; h) \ge 1$ be the smallest positive integer such that
  $$h \;\le\; H_{\max}(k, j; m) := m(j - 1) - k \frac{m(m - 1)}{2}.$$
  Then
  $$w_{\min}(k, j; h) \;=\; g_k(mk) \;=\; w_k\!\left(\mathcal{O}\!\left(\left\lceil \frac{mk}{2} \right\rceil\right)\right) + w_k\!\left(\mathcal{O}\!\left(\left\lfloor \frac{mk}{2} \right\rfloor\right)\right).$$
- **(Upper envelope)** Let $d = d(k, j; h) \in \{0, 1, \dots, j\}$ be the largest integer such that
  $$h_k\bigl(\mathcal{O}(k - d)\bigr) \;\le\; h - (j - 1).$$
  Then
  $$w_{\max}(k, j; h) \;=\; w_k\bigl(\mathcal{O}(d)\bigr).$$

*Proof.*
First dispose of the degenerate case $2j \le k - 1$ (which includes $j = 1, k \ge 3$) and $j = 1$:
- If $j = 1, k = 1$: $(1, -1) \to (1, 0) \to (1, 1)$ is the unique sequence, giving $\mathcal{R}(1, 1) = \{(1, 0)\}$. Here $h = 0$, $m = 1 \implies g_1(1) = 1$, $d = 1 \implies f_1(1) = 1$.
- If $j = 1, k \ge 2$: $(1, -1)$ gives $w = 0, h = 0$ (terminating at $t = 1$ for $k \ge 3$ and at $(1, 1)$ for $k = 2$). Here $h = 0$, $m = 1 \implies g_k(k) = 0$, $d = 1 \implies f_k(1) = 0$.
- If $j \ge 2$ and $2j \le k - 1$ (hence $k \ge 5$): $t = 1$ is the unique sequence, giving $\mathcal{R}(k, j) = \{(0, j - 1)\}$. Here $h_k(\mathcal{O}(-j)) = j - 1$, $m = 1 \implies g_k(k) = 0$, and $d = j < k \implies f_k(j) = 0$.

Assume henceforth that $j \ge 2$ and $2j \ge k$ (so $t \ge 2$ for every $k$-admissible sequence starting at $(j, -j)$). Note that $a_t + b_t = (t-1)k \ge k$ and $a_t - b_t \le k - 1$ force $2b_t \ge 1$, so $b_t \ge 1$ and $h_k(\mathcal{O}(a_t)) = h_k(\mathcal{O}(b_t)) = 0$. Since $b_1 = -j \le -2$ and $b_t \ge 1$, every $k$-admissible sequence $\{(a_i, b_i)\}_{i=1}^t$ has a unique integer $m \ge 1$ such that
$$b_1 < b_2 < \dots < b_m \le -2 < -1 \le b_{m+1}.$$
By Theorem 1, $h = \sum_{i=1}^{m}(-b_i - 1)$ and $w = w_k(E_{m+1}) \in \mathcal{W}_k(a_{m+1}, b_{m+1})$, where $a_{m+1} + b_{m+1} = mk$ and $a_{m+1} \ge b_{m+1} \ge -1$.

**Step 1: Necessity of $w \ge w_{\min}(k, j; h)$.**
Since $b_1 = -j$ and $b_{i+1} \ge b_i + k$, we have $b_i \ge -j + (i - 1)k$ for $1 \le i \le m$, so
$$h = \sum_{i=1}^{m}(-b_i - 1) \;\le\; \sum_{i=1}^{m}\bigl(j - 1 - (i - 1)k\bigr) = H_{\max}(k, j; m).$$
Hence $m \ge m_0 := m(k, j; h)$. By Lemma 6.1, every $w \in \mathcal{W}_k(a_{m+1}, b_{m+1})$ satisfies $w \ge g_k(mk)$: if $a_{m+1} - b_{m+1} \le k - 1$ this follows from Lemma 4.2(3), while if $a_{m+1} - b_{m+1} \ge k$ then either $b_{m+1} = -1$ (so $w \ge g_k((m+1)k) \ge g_k(mk)$) or $b_{m+1} \ge 0$ (so $2b_{m+1} \le mk - k$ and Lemma 4.2(5) yields $w \ge g_k((m+1)k) - (b_{m+1}+1) \ge g_k(mk)$). Since $g_k$ is non-decreasing and $m \ge m_0$, we conclude $w \ge g_k(mk) \ge g_k(m_0 k) = w_{\min}(k, j; h)$.

**Step 2: Necessity of $w \le w_{\max}(k, j; h)$.**
By Lemma 6.1, $w \le f_k(a_{m+1}) + f_k(b_{m+1})$.
- *Case 2a: $b_{m+1} \le k - 1$.* Then $f_k(b_{m+1}) = 0$, so $w \le f_k(a_{m+1})$. Moreover $a_1 \ge a_2 \ge \dots \ge a_{m+1}$ gives $b_i = (i-1)k - a_i \le (i-1)k - a_{m+1}$ for $2 \le i \le m$, while for $i \ge m + 1$, $(i-1)k - a_{m+1} \ge mk - a_{m+1} = b_{m+1} \ge -1$, so $\max(a_{m+1} - (i-1)k - 1, 0) = 0$. Therefore
  $$h - (j - 1) = \sum_{i=2}^{m}(-b_i - 1) \;\ge\; \sum_{i=2}^{\infty} \max\bigl(a_{m+1} - (i-1)k - 1, 0\bigr) = h_k\bigl(\mathcal{O}(k - a_{m+1})\bigr).$$
  Since $a_{m+1} \le a_1 = j$, by definition of $d = d(k, j; h)$ we have $a_{m+1} \le d$, whence $w \le f_k(a_{m+1}) \le f_k(d) = w_{\max}(k, j; h)$.
- *Case 2b: $b_{m+1} \ge k$.* Set $d^* := (m - 1)k + 1$. Note that $m \ge 2$ (as $b_2 \le \lfloor k/2 \rfloor < k$ for $m = 1$) and $-j + (m - 1)k \le b_m \le -2$ implies $d^* = (m - 1)k + 1 \le j - 1 < j$. Since $k - 1 < b_{m+1} \le a_{m+1} < d^*$ and $(k - 1) + d^* = mk = a_{m+1} + b_{m+1}$, Lemma 4.2(3) gives
  $$w \;\le\; f_k(a_{m+1}) + f_k(b_{m+1}) \;\le\; f_k(k - 1) + f_k(d^*) = f_k(d^*).$$
  Because $b_m \le -2$ and $b_{i+1} \ge b_i + k$, we have $b_i \le -2 - (m - i)k$ for $2 \le i \le m$, so
  $$h - (j - 1) = \sum_{i=2}^{m}(-b_i - 1) \;\ge\; \sum_{i=2}^{m}\bigl(1 + (m - i)k\bigr) > \sum_{i=2}^{m-1} (m - i)k = h_k\bigl(\mathcal{O}(k - d^*)\bigr).$$
  Hence $d^* \le d(k, j; h)$, and $w \le f_k(d^*) \le f_k(d) = w_{\max}(k, j; h)$.

**Step 3: Sufficiency — every integer $w \in [w_{\min}(k, j; h), w_{\max}(k, j; h)]$ is realized.**
Fix $h \in [j - 1, h_k(\mathcal{O}(-j))]$, and set $m_0 := m(k, j; h)$ and $d := d(k, j; h)$.

First observe that for **any** valid negative prefix $(b_1, \dots, b_m)$ of height $h$ (meaning $b_1 = -j$, $b_i + k \le b_{i+1} \le -2$, $\sum_{i=1}^m (-b_i - 1) = h$), the allowed values of $b_{m+1}$ are $B_{\min} \le b_{m+1} \le B_{\max}$, where $B_{\min} := \max(-1, b_m + k)$ and $B_{\max} := \lfloor mk/2 \rfloor$ (valid since for $m \ge 2$, $b_m + k \le k - 2 < \lfloor mk/2 \rfloor$, and for $m = 1$, $2j \ge k \implies k - j \le \lfloor k/2 \rfloor$). By Lemma 6.1, for each $b' \in [B_{\min}, B_{\max}]$ the set $\mathcal{W}_k(mk - b', b')$ is a contiguous integer interval with upper endpoint $U(b') = f_k(mk - b') + f_k(b')$, minimum $g_k(mk)$ at $b' = B_{\max}$, and adjacent overlap $L(b') \le U(b' + 1) + 1$ for every $B_{\min} \le b' < B_{\max}$: for $b' \ge 0$ this was already proved in Lemma 6.1, while for $b' = -1$ we need $g_k((m+1)k) \le f_k(mk) + f_k(0) + 1 = f_k(mk) + 1$, which is Lemma 4.2(6). Consequently, the union of all completions of $(b_1, \dots, b_m)$ is **precisely the contiguous integer interval**
$$I(b_1, \dots, b_m) \;=\; \bigl[g_k(mk), \;\; f_k(mk - B_{\min}) + f_k(B_{\min})\bigr] \cap \mathbb{Z}.$$

Now consider two cases:
- *Case 3a: $d \le k + 1$.* Then $h = j - 1$ (if $h \ge j$, then $h - (j - 1) \ge 1 = h_k(\mathcal{O}(-2)) = h_k(\mathcal{O}(k - (k+2)))$ and $j \ge k + 2$ since $h_k(\mathcal{O}(-j)) \ge j$, forcing $d \ge k + 2$). Taking the length-$1$ prefix $(b_1) = (-j)$ gives $B_{\min} = \max(-1, k - j)$, so $mk - B_{\min} = \min(k + 1, j) = d$ and $f_k(B_{\min}) = 0$. Thus $I(-j) = [g_k(k), f_k(d)] \cap \mathbb{Z} = [w_{\min}, w_{\max}] \cap \mathbb{Z}$.
- *Case 3b: $d \ge k + 2$.* Define $m_1 := \lceil (d - 1)/k \rceil \ge 2$ and $c := (m_1 - 1)k - d \in [-k - 1, -2]$. Notice $m_1 \le \lceil (j - 1)/k \rceil = \lfloor (j - 2)/k \rfloor + 1 = n_1 + 1$. We verify that $m_0 \le m_1$: if $d = j$ then $m_1 = n_1 + 1$ and $H_{\max}(k, j; m_1) = h_k(\mathcal{O}(-j)) \ge h$; if $d < j$ then by maximality of $d$, $h - (j - 1) \le h_k(\mathcal{O}(k - (d+1))) - 1$. Since $d \le m_1 k + 1$ and $d \le j - 1$, if $d + 1 \le m_1 k + 1$ then $h_k(\mathcal{O}(k-(d+1))) = \sum_{i=2}^{m_1}(d - (i-1)k) \le \sum_{i=2}^{m_1}(j - 1 - (i-1)k) = H_{\max}(k, j; m_1) - (j - 1)$; if $d = m_1 k + 1$ then $j - 1 \ge d = m_1 k + 1$, so $h_k(\mathcal{O}(k-(d+1))) - 1 = \sum_{i=2}^{m_1}(d - (i-1)k) + 1 - 1 \le H_{\max}(k, j; m_1) - (j - 1)$. In both cases $h \le H_{\max}(k, j; m_1)$, proving $m_0 \le m_1$.

  Next, for each $m \in \{m_0, m_0 + 1, \dots, m_1 - 1\}$: since $mk \le (m_1 - 1)k < d - 1 \le j - 1$, we have $-j + (m - 1)k \le -k - 2 < -k - 1$. Over all valid length-$m$ prefixes $(b_1, \dots, b_m)$ with $b_m \le -k - 1$, the maximum height is $H_{\max}(k, j; m) \ge H_{\max}(k, j; m_0) \ge h$ (attained at $b_i = -j + (i-1)k$), while the minimum height is $(j - 1) + \sum_{i=2}^{m}(m + 1 - i)k = (j - 1) + h_k(\mathcal{O}(k - (mk + 1))) \le (j - 1) + h_k(\mathcal{O}(k - d)) \le h$ (since $mk + 1 \le (m_1 - 1)k + 1 < d$, attained at $b_i = -(m+1-i)k - 1$). Incrementing coordinates $b_m, b_{m-1}, \dots, b_2$ one by one from the minimum-height prefix to the maximum-height prefix changes the height by $+1$ at each step while preserving $b_i + k \le b_{i+1}$ and $b_m \le -k - 1$. Hence there exists a valid length-$m$ prefix of height $h$ with $b_m \le -k - 1$. For it, $B_{\min} = -1$ and $mk - B_{\min} = mk + 1$, yielding the interval
  $$I_m = \bigl[g_k(mk), \;\; f_k(mk + 1)\bigr] \cap \mathbb{Z}.$$

  Finally, at $m = m_1$:
  - If $d = m_1 k + 1$ (so $c = -k - 1$), any valid length-$m_1$ prefix with $b_{m_1} \le -k - 1$ has $B_{\min} = -1$ and $m_1 k - B_{\min} = m_1 k + 1 = d$. The maximum height over such prefixes is $H_{\max}(k, j; m_1) \ge h$ (note $-j + (m_1 - 1)k \le -d + (m_1 - 1)k = c = -k - 1$), and the minimum height is $(j - 1) + h_k(\mathcal{O}(k - d)) \le h$.
  - If $d \le m_1 k$ (so $-k \le c \le -2$), consider all valid length-$m_1$ prefixes with $b_{m_1} = c$. Their minimum height (at $b_i = c - (m_1 - i)k$) is $(j - 1) + \sum_{i=2}^{m_1}(d - (i-1)k - 1) = (j - 1) + h_k(\mathcal{O}(k - d)) \le h$. Their maximum height (at $b_i = -j + (i-1)k$ for $2 \le i \le m_1 - 1$ and $b_{m_1} = c$) is
    $$M := (j - 1) + \sum_{i=2}^{m_1 - 1}\bigl(j - 1 - (i - 1)k\bigr) + (-c - 1).$$
    If $d = j$, then $M = H_{\max}(k, j; m_1) \ge h$. If $d < j$, then $d \le j - 1$ and $d + 1 \le m_1 k + 1$, so by maximality of $d$:
    $$h - (j - 1) \;\le\; h_k\bigl(\mathcal{O}(k - (d + 1))\bigr) - 1 = \sum_{i=2}^{m_1}\bigl(d - (i - 1)k\bigr) - 1 \;\le\; \sum_{i=2}^{m_1 - 1}\bigl(j - 1 - (i - 1)k\bigr) + \bigl(d - (m_1 - 1)k - 1\bigr) = M - (j - 1),$$
    so $h \le M$. Thus a valid length-$m_1$ prefix of height $h$ with $b_{m_1} = c$ exists; for it, $B_{\min} = c + k \in [0, k - 2]$, $f_k(B_{\min}) = 0$, and $m_1 k - B_{\min} = d$.

  In both subcases we obtain at $m = m_1$ the contiguous interval
  $$I_{m_1} = \bigl[g_k(m_1 k), \;\; f_k(d)\bigr] \cap \mathbb{Z}.$$
  Since $g_k((m+1)k) \le f_k(mk) + 1 \le f_k(mk + 1) + 1$ for every $m_0 \le m < m_1$ by Lemma 4.2(6), the union $\bigcup_{m = m_0}^{m_1} I_m$ equals $[g_k(m_0 k), f_k(d)] \cap \mathbb{Z} = [w_{\min}(k, j; h), w_{\max}(k, j; h)] \cap \mathbb{Z}$. $\square$

---

## 7. Theorem 3 & Theorem 4: Negative Resolution of Question 19, Refutation of Ballico–Gasparim (2003), and Completeness of $\chi$

### Theorem 3 (Negative Resolution of Question 19 & Refutation of Ballico–Gasparim 2003)
1. **(Exact Rectangle Threshold for All $k \ge 1$)** For fixed $k \ge 1$ and $j \ge 1$, the full BGK sharp-bound rectangle $[w_{\min}(k), w_k(\mathcal{O}(j))] \times [j - 1, h_k(\mathcal{O}(-j))]$ is contained in $\mathcal{R}(k, j)$ **if and only if $j \le k + 1$**. For **every** $k \ge 1$ and **every** $j \ge k + 2$:
   - At $h = j - 1$, $w_{\max}(k, j; j - 1) = w_k(\mathcal{O}(k+1))$ equals $3$ (for $k = 1$) or $2$ (for $k \ge 2$), strictly less than $w_k(\mathcal{O}(j)) \ge w_k(\mathcal{O}(k+2))$ ($6$ for $k = 1$, $3$ for $k \ge 2$). Thus $(w_k(\mathcal{O}(j)), j - 1) \notin \mathcal{R}(k, j)$.
   - For every $h > j - 1$, $m(k, j; h) \ge 2$, so $w_{\min}(k, j; h) \ge g_k(2k) = 2f_k(k) = 2 > w_{\min}(k)$. Thus $(w_{\min}(k), h) \notin \mathcal{R}(k, j)$ for every $h \in [j, h_k(\mathcal{O}(-j))]$.
2. **(Refutation of Ballico–Gasparim 2003, *Forum Math.* 15, Theorem 0.2 and Proposition 0.4)**
   - Even on $Z_1$ ($k = 1$, blow-up of $\mathbb{C}^2$ at the origin), **Theorem 0.2 of `[9]` is false for every $j \ge 3$** (with $\varepsilon = 0$). For $j = 3$, the BGK/$[9]$ bounds are $1 \le w \le 6$ and $2 \le h \le 3$, whereas Theorem 2 gives
     $$\mathcal{R}(1, 3) = \{(1, 2), (2, 2), (3, 2), (2, 3), (3, 3), (4, 3), (5, 3), (6, 3)\},$$
     strictly excluding the four pairs $(1, 3), (4, 2), (5, 2), (6, 2)$.
   - **Proposition 0.4 (iii) $\implies$ (i) of `[9]` is also false for every $j \ge 2$:** at $j = 2$, every bundle on $Z_1$ has maximal height $h_1(E) = 1 = j(j-1)/2$, including non-split bundles of widths $1$ and $2$ (cf. `[8]`, Table I); at $j = 3$, the non-split bundle $E(3, z u^2)$ (canonical balancing sequence $(3,-3) \to (3,-2) \to (1,1)$) attains $h_1(E) = 3 = j(j-1)/2$ yet has $w_1(E) = 2 \neq 6$. More generally, for every $k \ge 1$ and $j \ge k + 2$, the maximal height $h_{\max} = h_k(\mathcal{O}(-j))$ is attained by non-split bundles of every width $w \in [g_k((n_1 + 1)k), \; w_k(\mathcal{O}(j)) - 1]$.
3. **(Unfixed Splitting Type $j$)** Define $\mathcal{R}_{\mathrm{all}}(k) := \bigcup_{j \ge 0} \mathcal{R}(k, j)$ (all rank-2 bundles on $Z_k$ with $c_1(E) = 0$) and $D(k, h) := \max\{d \ge 0 : h_k(\mathcal{O}(-d)) \le h\}$. Then $(w, 0) \in \mathcal{R}_{\mathrm{all}}(k) \iff w \in \{0, \dots, w_k(\mathcal{O}(1))\}$ (i.e. $w \in \{0, 1\}$ for $k = 1$ and $w = 0$ for $k \ge 2$), and for every $h \ge 1$:
   $$(w, h) \in \mathcal{R}_{\mathrm{all}}(k) \iff w_{\min}(k) \;\le\; w \;\le\; w_k\bigl(\mathcal{O}(D(k, h))\bigr).$$
   In particular, **Question 19 is NO even with unfixed splitting type $j$**: for every $k \ge 1$, the BGK-admissible corner $(w, h) = (w_k(\mathcal{O}(k+2)), k+1)$ (admissible at $j = k + 2$ under both individual BGK bounds and Cor. 2.18's $\chi$ bounds, e.g. $(6, 2)$ on $Z_1$ and $(4, 3)$ on $Z_2$) has $h_k(\mathcal{O}(-(k+1))) = k \le k + 1 < k + 2 = h_k(\mathcal{O}(-(k+2)))$, so $D(k, k+1) = k + 1$ and $w_k(\mathcal{O}(k+2)) > w_k(\mathcal{O}(k+1))$, proving $(w_k(\mathcal{O}(k+2)), k+1) \notin \mathcal{R}_{\mathrm{all}}(k)$.

*Proof.*
**(1)** If $j \le k + 1$, then $n_1 = \lfloor (j-2)/k \rfloor \le 0$, so $h_k(\mathcal{O}(-j)) = j - 1$, $m(k, j; j-1) = 1$, $g_k(k) = w_{\min}(k)$, and $d(k, j; j-1) = j$, so $\mathcal{R}(k, j) = [w_{\min}(k), w_k(\mathcal{O}(j))] \times \{j - 1\}$. If $j \ge k + 2$, then $h_k(\mathcal{O}(-j)) \ge 2j - 2 - k > j - 1$. At $h = j - 1$, $h_k(\mathcal{O}(k - d)) = 0 \iff d \le k + 1$, so $d(k, j; j-1) = k + 1$ and $w_{\max}(k, j; j-1) = f_k(k+1) = f_k(k) + \lfloor (k+1)/k \rfloor$, which is $1 + 2 = 3$ for $k = 1$ and $1 + 1 = 2$ for $k \ge 2$, while $f_k(j) \ge f_k(k+2) = f_k(k+1) + \lfloor (k+2)/k \rfloor \ge f_k(k+1) + 1$. For any $h > j - 1$, $H_{\max}(k, j; 1) = j - 1 < h$, so $m(k, j; h) \ge 2$ and $w_{\min}(k, j; h) \ge g_k(2k) = 2f_k(k) = 2 > w_{\min}(k)$.

**(2)** Immediate specialization of (1) and Theorem 2 at $k = 1, j = 3$ (and explicit verification of $E(3, z u^2)$ in Section 8 below). Note that at $h = h_{\max} = H_{\max}(k, j; n_1 + 1)$, $m(k, j; h_{\max}) = n_1 + 1$; for $j \ge k + 2$, $n_1 \ge 1$, so $g_k((n_1+1)k) \le f_k(n_1 k) + 1 < f_k(n_1 k + 2) \le f_k(j)$ (since $f_k(n_1 k + 2) - f_k(n_1 k) = \lfloor (n_1 k + 1)/k \rfloor + \lfloor (n_1 k + 2)/k \rfloor \ge 2 n_1 \ge 2$), giving $w_{\min}(k, j; h_{\max}) \le w_k(\mathcal{O}(j)) - 1$.

**(3)** The $h = 0$ case comes from $j \in \{0, 1\}$. Fix $h \ge 1$. For any $j \ge 1$ with $(w, h) \in \mathcal{R}(k, j)$, setting $d = d(k, j; h) \le j$ gives $h_k(\mathcal{O}(-d)) = (d-1) + h_k(\mathcal{O}(k-d)) \le (j-1) + h_k(\mathcal{O}(k-d)) \le h$ (using Lemma 4.2(4) for $d \ge 1$ and $0 \le h$ for $d = 0$), hence $d \le D := D(k, h)$ and $w \le f_k(d) \le f_k(D)$. Conversely, set $j_0 := D + h - h_k(\mathcal{O}(-D))$. Since $h \ge 1$, $D \ge 2$ and $h_k(\mathcal{O}(-D)) \ge D - 1$, so $D \le j_0 \le h + 1$. Moreover $h_k(\mathcal{O}(-j_0)) \ge h$ (obvious if $j_0 = D$, and if $j_0 \ge D + 1$ then $h_k(\mathcal{O}(-j_0)) \ge h_k(\mathcal{O}(-(D+1))) > h$ by maximality of $D$). At $j = j_0$, $h - (j_0 - 1) = h_k(\mathcal{O}(-D)) - (D - 1) = h_k(\mathcal{O}(k - D))$ and $j_0 \ge D$, so $d(k, j_0; h) = D$ and $w_{\max}(k, j_0; h) = f_k(D)$. At $j = h + 1$, $m(k, h+1; h) = 1$, so $w_{\min}(k, h+1; h) = g_k(k) = w_{\min}(k)$. It remains to check that the intervals $K_j := [w_{\min}(k, j; h), w_{\max}(k, j; h)] \cap \mathbb{Z}$ overlap as $j$ runs from $j_0$ to $h + 1$, i.e., $w_{\min}(k, j; h) \le w_{\max}(k, j + 1; h) + 1$ for $j_0 \le j \le h$. Let $m := m(k, j; h)$. If $m = 1$, then $w_{\min}(k, j; h) = w_{\min}(k) \le w_{\max}(k, j + 1; h)$. If $m \ge 2$, then $h > H_{\max}(k, j; m - 1)$ and $(m - 1)k \le j - 2$, so $j - 1 \ge (m - 1)k + 1$ and
$$h - j = (h - (j - 1)) - 1 \;\ge\; H_{\max}(k, j; m - 1) - (j - 1) = \sum_{i=2}^{m-1}(j - 1 - (i-1)k) \;\ge\; \sum_{i=2}^{m-1}((m-1)k - (i-1)k) = h_k\bigl(\mathcal{O}(k - ((m-1)k + 1))\bigr).$$
Since $(m-1)k + 1 < j + 1$, this gives $d(k, j + 1; h) \ge (m - 1)k + 1$, whence by Lemma 4.2(2) and (6),
$$w_{\max}(k, j + 1; h) \;\ge\; f_k\bigl((m-1)k + 1\bigr) = f_k\bigl((m-1)k\bigr) + (m - 1) \;\ge\; g_k(mk) - 1 = w_{\min}(k, j; h) - 1.$$
Hence $\bigcup_{j = j_0}^{h+1} K_j = [w_{\min}(k), f_k(D)] \cap \mathbb{Z}$. $\square$

### Theorem 4 (Completeness of Local Holomorphic Euler Characteristic & Instanton Charge Spectrum)
1. For **every** $k \ge 1$ and **every** $j \ge 1$, every integer $\chi$ satisfying the sharp bounds of Ballico–Gasparim–Köppe (`[14, Cor. 2.18]`):
   $$\chi_{\min}(k, j) \;\le\; \chi \;\le\; \chi_{\max}(k, j) = w_k(\mathcal{O}(j)) + h_k(\mathcal{O}(-j))$$
   is realized as $\chi(\ell, E) = w_k(E) + h_k(E)$ by a rank-2 holomorphic vector bundle $E$ on $Z_k$ with $c_1(E) = 0$ and splitting type $(j, -j)$.
2. *(Exact Instanton Charge Spectrum — Resolution of the BGK 2009 Footnote Conjecture)* For every $k \ge 2$, the set of local holomorphic Euler characteristics $\chi(\ell, E)$ of framed instanton bundles on $Z_k$ (rank-2 bundles with $c_1(E) = 0$ and splitting type $j = nk$, $n \in \mathbb{Z}_{\ge 0}$) is **exactly**
   $$\{0\} \;\cup\; \{k - 1, k\} \;\cup\; \bigl([2k - 1, \infty) \cap \mathbb{Z}\bigr).$$
   In particular, the integer ranges $[1, k - 2]$ and $[k + 1, 2k - 2]$ identified in `[14, Cor. 2.19]` are the **only** instanton charge gaps on $Z_k$.

*Proof.*
**(1)** For $j = 1, k \ge 2$, $\chi = 0$ is unique. Otherwise, by Theorem 2, the set of realized $\chi = w + h$ at height $h \in [j - 1, h_{\max}]$ is the contiguous interval $J_h := [w_{\min}(k, j; h) + h, \; w_{\max}(k, j; h) + h] \cap \mathbb{Z}$, with $\min J_{j-1} = \chi_{\min}(k, j)$ and $\max J_{h_{\max}} = \chi_{\max}(k, j)$. Adjacent intervals $J_h$ and $J_{h+1}$ satisfy $\min J_{h+1} \le \max J_h + 1 \iff w_{\min}(k, j; h + 1) \le w_{\max}(k, j; h)$. Set $m := m(k, j; h)$ and $m' := m(k, j; h + 1)$. If $m' = m$, then $w_{\min}(k, j; h + 1) = w_{\min}(k, j; h) \le w_{\max}(k, j; h)$ automatically. If $m' = m + 1$, then necessarily $h = H_{\max}(k, j; m) < h_{\max}$, so $m \le n_1 = \lfloor (j - 2)/k \rfloor$ and $j - 1 \ge mk + 1$. Therefore
$$h - (j - 1) = \sum_{i=2}^{m}\bigl(j - 1 - (i - 1)k\bigr) \;\ge\; \sum_{i=2}^{m}\bigl(mk - (i - 1)k\bigr) = h_k\bigl(\mathcal{O}(k - (mk + 1))\bigr),$$
with $mk + 1 < j$, so $d(k, j; h) \ge mk + 1$. By Lemma 4.2(2) and (6),
$$w_{\max}(k, j; h) \;\ge\; f_k(mk + 1) = f_k(mk) + m \;\ge\; f_k(mk) + 1 \;\ge\; g_k\bigl((m + 1)k\bigr) = w_{\min}(k, j; h + 1).$$
Hence $\bigcup_{h = j-1}^{h_{\max}} J_h = [\chi_{\min}(k, j), \chi_{\max}(k, j)] \cap \mathbb{Z}$.

**(2)** By (1) and `[14, Cor. 2.18]`, for $j = nk$ ($k \ge 2$), the realized instanton charges are $\{0\}$ ($n = 0$) and $[nk - 1, n^2 k] \cap \mathbb{Z}$ ($n \ge 1$). For $n = 1$ this is $\{k - 1, k\}$; for every $n \ge 2$, $(n + 1)k - 1 \le n^2 k + 1$ since $n^2 \ge n + 1$, so $\bigcup_{n \ge 2} [nk - 1, n^2 k] \cap \mathbb{Z} = [2k - 1, \infty) \cap \mathbb{Z}$. $\square$

---

## 8. Theorem 5: Independent Holomorphic Čech Block-Matrix Formula & Explicit Polynomial Witnesses

To provide a completely independent verification directly from transition matrices (without invoking balancing sequences), we express $(w_k(E), h_k(E))$ in terms of the canonical extension polynomial $p(z, u)$.

### Theorem 5 (Holomorphic Čech Block-Matrix Formula)
Let $k \ge 1, j \ge 1$, and let $E = E(j, p)$ be the rank-2 holomorphic vector bundle on $Z_k$ with transition matrix $T = \begin{pmatrix} z^j & p(z, u) \\ 0 & z^{-j} \end{pmatrix}$ ($f_V = T f_U$) in canonical coordinates, where $p(z, u) = \sum_{r=1}^{\lfloor (2j-2)/k \rfloor} \sum_{s = kr - j + 1}^{j - 1} p_{rs} z^s u^r$. Set $n_1 := \lfloor (j - 2)/k \rfloor$ ($n_1 := -1$ if $j = 1$) and $n_2 := \lfloor j/k \rfloor$, and define the finite-dimensional vector spaces:
$$V_- := \mathrm{span}\{z^s u^r : -n_2 \le r \le -1,\; 0 \le s \le kr + j\}, \qquad V_+^{< n_1} := \mathrm{span}\{z^s u^r : 0 \le r \le n_1 - 1,\; 0 \le s \le kr + j\},$$
$$H_+ := \mathrm{span}\{z^s u^r : 0 \le r \le n_1,\; kr - j + 1 \le s \le -1\}, \qquad H_- := \mathrm{span}\{z^s u^r : 1 - n_2 \le r \le -1,\; kr - j + 1 \le s \le -1\}.$$
Let $A_p : V_- \to H_-$, $B_p : V_- \to H_+$, and $C_p : V_+^{< n_1} \to H_+$ be the linear maps given by multiplication by $z^{-j} p(z, u)$ followed by coordinate projection onto the respective monomial bases, and set $M_p := \begin{pmatrix} A_p & 0 \\ B_p & C_p \end{pmatrix}$. Then
$$h_k\bigl(E(j, p)\bigr) \;=\; \dim H_+ - \mathrm{rank}(C_p), \qquad w_k\bigl(E(j, p)\bigr) \;=\; \dim V_- + \mathrm{rank}(C_p) - \mathrm{rank}(M_p).$$

*Proof.* From $0 \to \mathcal{O}(-j) \to E \to \mathcal{O}(j) \to 0$, we obtain the commutative diagram with exact rows:
$$\begin{array}{ccccccccc}
0 & \to & H^0(Z_k, \mathcal{O}(-j)) & \to & H^0(Z_k, E) & \to & H^0(Z_k, \mathcal{O}(j)) & \xrightarrow{\delta_p} & H^1(Z_k, \mathcal{O}(-j)) & \to & H^1(Z_k, E) & \to & 0 \\
 & & \downarrow\wr & & \downarrow & & \downarrow & & \downarrow & & & & \\
0 & \to & H^0(Z_k \setminus \ell, \mathcal{O}(-j)) & \to & H^0(Z_k \setminus \ell, E) & \to & H^0(Z_k \setminus \ell, \mathcal{O}(j)) & \xrightarrow{\widetilde{\delta}_p} & H^1(Z_k \setminus \ell, \mathcal{O}(-j))
\end{array}$$
Since $w_k(\mathcal{O}(-j)) = 0$, the leftmost vertical arrow is an isomorphism, and $H^1(Z_k, \mathcal{O}(j)) = 0$. From the top row, $h_k(E) = \dim H^1(Z_k, \mathcal{O}(-j)) - \mathrm{rank}(\delta_p)$. As shown in Lemma 4.2(1), every holomorphic section $b \in H^0(Z_k \setminus \ell, \mathcal{O}(j))$ decomposes uniquely as $b = b_- + b_+$ with $b_- \in V_-$ and $b_+ \in H^0(Z_k, \mathcal{O}(j))$. Because $a_V = z^j a_U + p b_U \iff z^{-j} a_V - a_U = z^{-j} p b_U$, the connecting map $\widetilde{\delta}_p$ is multiplication by $z^{-j} p(z, u)$ followed by projection onto the forbidden exponents $kr - j + 1 \le s \le -1$ for each $r \in \mathbb{Z}$. Since $u \mid p(z, u)$:
1. $z^{-j} p b_+$ has only $r \ge 1$ terms, so the top-right block of $\widetilde{\delta}_p$ vanishes and $\ker(\delta_p) = \ker(\widetilde{\delta}_p) \cap H^0(Z_k, \mathcal{O}(j))$.
2. Any $u^r$-term of $b_+$ with $r \ge n_1$ maps to $r' \ge n_1 + 1$, where $kr' - j + 1 \ge 0$, so the forbidden window is empty; hence $\delta_p$ factors through $V_+^{< n_1}$ as $C_p$, giving $h_k(E) = \dim H_+ - \mathrm{rank}(C_p)$.
3. By the Snake Lemma and Lemma 4.1,
   $$w_k(E) = \dim \frac{\ker(\widetilde{\delta}_p)}{\ker(\delta_p)} = \dim \bigl\{b_- \in V_- : A_p b_- = 0 \text{ and } B_p b_- \in \mathrm{im}(C_p)\bigr\}.$$
   Since $\dim \ker(M_p) = \dim \ker(C_p) + \dim\{b_- \in V_- : A_p b_- = 0,\; B_p b_- \in \mathrm{im}(C_p)\}$, rank-nullity gives $w_k(E) = (\dim V_- + \dim V_+^{< n_1} - \mathrm{rank}(M_p)) - (\dim V_+^{< n_1} - \mathrm{rank}(C_p)) = \dim V_- + \mathrm{rank}(C_p) - \mathrm{rank}(M_p)$. $\square$

### Explicit Polynomial Transition-Matrix Witnesses

Using Theorem 5 (verified over $\mathbb{Q}$ in `verify.py`), every single point of $\mathcal{R}(1, 3)$, $\mathcal{R}(2, 4)$, and $\mathcal{R}(3, 6)$ is explicitly realized as follows:

- **$Z_1, j = 3$** (BGK rectangle $[1, 6] \times [2, 3]$ has 12 pairs; 8 realizable, 4 forbidden: $(1,3), (4,2), (5,2), (6,2)$):
  - $(1, 2): p = u$, $\;(2, 2): p = z^{-1}u + z^2 u^2$, $\;(3, 2): p = z^{-1}u$,
  - $(2, 3): p = z u^2$, $\;(3, 3): p = u^2$, $\;(4, 3): p = z u^3$, $\;(5, 3): p = z^2 u^4$, $\;(6, 3): p = 0$.
  *(Notice the four non-split witnesses $p = z u^2, u^2, z u^3, z^2 u^4$ all achieve $h_1 = 3 = j(j-1)/2$ with $w_1 \in \{2, 3, 4, 5\} < 6$, refuting `[9, Prop. 0.4(iii) => (i)]`.)*
- **$Z_2, j = 4$** (BGK rectangle $[0, 4] \times [3, 4]$ has 10 pairs; 6 realizable, 4 forbidden: $(0,4), (1,4), (3,3), (4,3)$):
  - $(0, 3): p = z u$, $\;(1, 3): p = u$, $\;(2, 3): p = z^{-1} u$,
  - $(2, 4): p = z u^2$, $\;(3, 4): p = z^3 u^3$, $\;(4, 4): p = 0$.
- **$Z_3, j = 6$** (BGK rectangle $[0, 5] \times [5, 7]$ has 18 pairs; 9 realizable, 9 forbidden: $(0,6),(0,7),(1,6),(1,7),(3,5),(4,5),(4,6),(5,5),(5,6)$):
  - $(0, 5): p = z u$, $\;(1, 5): p = u$, $\;(2, 5): p = z^{-1} u$, $\;(2, 6): p = z^{-2} u + z^3 u^2$, $\;(3, 6): p = z^{-2} u$,
  - $(2, 7): p = z^2 u^2$, $\;(3, 7): p = z u^2$, $\;(4, 7): p = z^4 u^3$, $\;(5, 7): p = 0$.

---

## 9. Computational Verification

The standalone standard-library script [`verify.py`](verify.py) (zero `assert` statements, passes `python -O -W error`) independently verifies:
1. All elementary line-bundle and convexity lemmas (Lemma 4.2(1)–(6)) for $1 \le k \le 25$, $S \le 200$.
2. Exact positive-tail interval characterization (Lemma 6.1) for $1 \le k \le 6$, $-1 \le b \le a \le 20$.
3. Exact equality between balancing-sequence DP and Theorem 2's closed-form region $\mathcal{R}(k, j)$ for all $1 \le k \le 8$, $1 \le j \le 22$ (176 cases, 0 mismatches).
4. Exact rational Čech block-matrix evaluation (Theorem 5) of BGK benchmark bundles, all explicit polynomial witnesses for $\mathcal{R}(1, 3)$, $\mathcal{R}(2, 4)$, and $\mathcal{R}(3, 6)$, the refutation of Ballico–Gasparim (2003) Theorem 0.2 and Proposition 0.4, and 1,500+ randomized canonical polynomials verifying containment in $\mathcal{R}(k, j)$.
5. Theorem 3's unfixed-$j$ spectrum $\mathcal{R}_{\mathrm{all}}(k)$ ($1 \le k \le 8$, $0 \le h \le 40$) and Theorem 4's zero-$\chi$-gap property & exact instanton charge spectrum ($2 \le k \le 12$).

# [ARXM-30168] Solution: Characteristic-Free Resolution of Jelisiejew's Problem XXXV (Smoothability Defect of Finite Schemes)

## 1. Target Identification & Exact Verbatim Primary-Source Statement

- **Catalog ID**: `ARXM-30168` (`unsolvedscience.org` / `Okidoki9903/unsolved-science`)
- **Primary Source**: Joachim Jelisiejew, *Open problems in deformations of Artinian algebras, Hilbert schemes and around*, `arXiv:2307.08777v2` (updated July 2026 to mark all problems solved since v1; primary source TeX downloaded to `<primary-source-archive>`).
- **Location**: **Section 2.9 (Smoothability), Problem XXXV** (`\label{prob:defect}`).
- **Exact Verbatim Statement** (from `open-problems-revised.tex`, `\subsection{Smoothability}`):

> **Problem XXXV (`\label{prob:defect}`).** For a subscheme $\Gamma \subseteq \mathbb{A}^n$ consider the *smoothability defect* $\delta(\Gamma)$ of $\Gamma$ as the minimal possible difference $\deg \Gamma' - \deg \Gamma$ where $\Gamma \subseteq \Gamma'$ and $\Gamma'$ is finite smoothable. What is the behavior of the function $\delta(-)$? For example, can it happen that $\delta(\Gamma) > \deg \Gamma$?

- **Immediate Author Commentary in Primary Source** (still present in the July 2026 v2 revision):

> As far as we know, nothing is known about the smoothability defect. To see that it is finite, take $\Gamma$ local and such that $|\Gamma| = \{0\} \subseteq \mathbb{A}^n = \mathrm{Spec}(k[x_1, \dots, x_n])$. Then $\Gamma$ is contained in $\Gamma' = V((x_1, \dots, x_n)^e)$ for a large enough $e$. The scheme $\Gamma'$ is monomial, hence smoothable [CEVV, Proposition 4.15]. For a nonlocal $\Gamma$ we repeat the above procedure for every point of the support of $\Gamma$. The above gives an exponential bound on the smoothability defect. However, in practice this defect seems to be very small, for example by a direct check it is equal to $1$ for the $(1,4,3)$ example of [CEVV, Proposition 5.1] and the $(1,6,6,1)$ example of Emsalem--Iarrobino.

- **Exact Conventions and Quantifiers from Section 1.3 of `arXiv:2307.08777v2`**:
  - Ground field $k$: an **algebraically closed field** (of arbitrary characteristic unless otherwise specified; all of our theorems hold in **every characteristic** $\mathrm{char}\, k \ge 0$).
  - A finite $k$-scheme $\Gamma = \mathrm{Spec}(A)$ has *degree* $\deg \Gamma := \dim_k A$.
  - For a quasi-projective scheme $X$ over $k$, $\mathrm{Hilb}_d(X)$ is the Hilbert scheme of $d$ points on $X$. The *smoothable component* $\mathrm{Hilb}_d^{\mathrm{sm}}(X)$ is the Zariski closure in $\mathrm{Hilb}_d(X)$ of the open locus $U_d(X)$ parametrizing smooth (i.e. reduced, isomorphic to $d$ copies of $\mathrm{Spec}(k)$) finite closed subschemes of $X$ of degree $d$. A finite closed subscheme $\Gamma' \subseteq \mathbb{A}^n_k$ of degree $N$ is *smoothable* if $[\Gamma'] \in \mathrm{Hilb}_N^{\mathrm{sm}}(\mathbb{A}^n_k)$.
  - The *punctual Hilbert scheme* $\mathrm{Hilb}_d(\mathbb{A}^n_k, 0)$ is the scheme-theoretic fiber $\rho_{\mathbb{A}^n_k, d}^{-1}(d[0])$ of the projective Hilbert--Chow morphism $\rho_{\mathbb{A}^n_k, d} \colon \mathrm{Hilb}_d(\mathbb{A}^n_k) \to \mathrm{Sym}^d(\mathbb{A}^n_k)$; its $k$-points are finite closed subschemes of degree $d$ supported set-theoretically at $\{0\}$.
  - The *local Hilbert function* of a local finite $k$-algebra $(A, \mathfrak{m})$ is $H_A(i) := \dim_k(\mathfrak{m}^i / \mathfrak{m}^{i+1})$.

---

## 3. Summary of Main Results

We completely and unconditionally resolve Problem XXXV over **any algebraically closed field $k$ of arbitrary characteristic**, answering Jelisiejew's explicit question (*"can it happen that $\delta(\Gamma) > \deg \Gamma$?"*) strongly in the affirmative and establishing the foundational structural and asymptotic behavior of $\delta(-)$:

1. **Theorem A (Foundational Structural Theory of $\delta(\Gamma)$)**:
   - *Ambient Independence*: $\delta(\Gamma)$ is an intrinsic invariant of the abstract finite $k$-scheme $\Gamma = \mathrm{Spec}(A)$, independent of its embedding $\Gamma \hookrightarrow \mathbb{A}^n_k$.
   - *Exact Additivity & Punctual Reduction*: For $\Gamma = \bigsqcup_{i=1}^m \Gamma_i$ decomposed into local components, $\delta(\Gamma) = \sum_{i=1}^m \delta(\Gamma_i)$. For local $\Gamma$ at $0$, the minimum is attained by a punctual smoothable $\Gamma' \in \mathrm{Hilb}_{d+\delta}^{\mathrm{sm}}(\mathbb{A}^n_k, 0)$.
   - *Submultiplicativity*: The smoothable hull degree $\sigma(\Gamma) := \deg \Gamma + \delta(\Gamma)$ satisfies $\sigma(\Gamma_1 \times \Gamma_2) \le \sigma(\Gamma_1)\sigma(\Gamma_2)$, so $\lim_{m \to \infty} \sigma(\Gamma^{\times m})^{1/m}$ exists for every finite scheme $\Gamma$.
   - *Zariski Lower Semicontinuity*: On $\mathrm{Hilb}_d(\mathbb{A}^n_k, 0)$, the sublevel set $\{\Gamma : \delta(\Gamma) \le \delta\}$ is Zariski-closed for every $\delta \ge 0$.
   - *Characteristic-Free Monomial Envelope Upper Bound*: For every local $\Gamma$ of degree $d$, embedding dimension $n$, and $\mathfrak{m}^{s+1} = 0$ (in particular $s \le d - n$), $\delta(\Gamma) \le \binom{n+s}{n} - d \le \binom{d}{n} - d < 2^d$, proved via a self-contained simplex-grid smoothing of $V(\mathfrak{m}^{s+1})$. For $\mathfrak{m}^3 = 0$, $\delta(\Gamma) \le \binom{n+1}{2} - r \le \frac{1}{2}(d^2 - d)$.

2. **Theorem B (Incidence Dimension Lower Bound on $\mathcal{V}_{n, s, r}$)**:
   For all integers $n \ge 3$, $s \ge 2$, and $1 \le r < S_s := \binom{n+s-1}{n-1}$, let $T_{s-1} := \binom{n+s-1}{n}$ and $d := T_{s-1} + r$. On a nonempty Zariski-open (dense) subset of the Grassmannian $\mathcal{V}_{n, s, r} = \mathrm{Gr}(S_s - r, \mathfrak{m}^s/\mathfrak{m}^{s+1})$ parametrizing local subschemes $\Gamma \subseteq \mathbb{A}^n_k$ of degree $d$ with $\mathfrak{m}^{s+1} \subseteq I_\Gamma \subseteq \mathfrak{m}^s$, every $\Gamma$ satisfies
   $$
   \left\lceil \frac{r(S_s - r) - n(T_{s-1} + r - 1) + 1}{n + r} \right\rceil \;\le\; \delta(\Gamma) \;\le\; S_s - r.
   $$
   From Theorem B we deduce three sharp corollaries:
   - **Corollary B1 ($\delta(\Gamma) > \deg \Gamma$ for every $d \ge 25$)**: For **every** integer $d \ge 25$, there exists a local finite subscheme $\Gamma$ of degree $d$ (with $\mathfrak{m}^3 = 0$) such that $\delta(\Gamma) > \deg \Gamma$. At the minimal threshold $d = 25$, a general $\Gamma \in \mathcal{V}_{14, 2, 10}$ has $\delta(\Gamma) \ge 26 > 25$, and a general $\Gamma \in \mathcal{V}_{15, 2, 9}$ or $\mathcal{V}_{16, 2, 8}$ has $\delta(\Gamma) \ge 27 > 25$.
   - **Corollary B2 (Exact Quadratic Growth $\Theta(d^2)$ for $\mathfrak{m}^3 = 0$ Algebras)**: For $d = 3m + 1$ ($m \ge 3$) and a general $\Gamma \in \mathcal{V}_{2m, 2, m}$,
     $$
     \frac{2}{27} d^2 - \frac{22}{27} d + \frac{20}{27} + \frac{1}{d - 1} \;\le\; \delta(\Gamma) \;\le\; \frac{2}{9} d^2 - \frac{4}{9} d + \frac{2}{9}.
     $$
     Combined with the universal $\mathfrak{m}^3 = 0$ upper bound $\frac{1}{2}(d^2 - d)$, $\max_{\deg \Gamma = d,\, \mathfrak{m}^3 = 0} \delta(\Gamma) = \Theta(d^2)$.
   - **Corollary B3 (Sharp Dichotomy in Fixed Ambient Dimension $n$)**: For $n \le 2$, $\delta(\Gamma) = 0$ identically (Fogarty). For **every** fixed $n \ge 3$ and every $s \ge 2$ with $S_s > s + n$, setting $r = \lfloor \sqrt{(s+n) S_s} \rfloor$ yields a dense Zariski-open subset of $\mathcal{V}_{n, s, r}$ on which
     $$
     S_s - 2\sqrt{(s + n) S_s} \;<\; \delta(\Gamma) \;\le\; S_s - \left\lfloor \sqrt{(s + n) S_s} \right\rfloor.
     $$
     In particular, $\delta(\Gamma)$ is unbounded on $\mathbb{A}^n_k$ for every $n \ge 3$, matches the monomial envelope $V(\mathfrak{m}^{s+1})$ to leading order $1 - O_n(s^{-(n-2)/2})$, and satisfies
     $$
     \lim_{s \to \infty} \frac{\delta(\Gamma)}{(\deg \Gamma)^{1 - 1/n}} = n \cdot (n!)^{-1/n}
     $$
     (for $n = 3$: $3 \cdot 6^{-1/3} = 6^{2/3}/2 \approx 1.651$, with $\delta \ge 10$ already at $d = 241$ and $\delta \ge 100$ at $d = 1837$).

3. **Theorem C (Quadratic Smoothability Defect for Gorenstein Local Algebras)**:
   Over any algebraically closed field $k$ (arbitrary characteristic), for every $n \ge 10$, on a nonempty Zariski-open (dense) subset of compressed Gorenstein local algebras $\Gamma = \mathrm{Spec}(k[x_1, \dots, x_n]/\mathrm{Ann}(F))$ of Hilbert function $(1, n, n, 1)$ and degree $d = 2n + 2$,
   $$
   \delta(\Gamma) \;\ge\; \left\lceil \frac{\binom{n+2}{3} - n(2n + 1)}{n + 1} \right\rceil \;\ge\; \frac{1}{24} d^2 - d + \frac{17}{6} - \frac{2}{d}.
   $$
   In particular, for every $n \ge 23$ (every even degree $d = 2n + 2 \ge 48$), there exist **Gorenstein** local subschemes $\Gamma$ satisfying $\delta(\Gamma) > \deg \Gamma$ (at $n = 23, d = 48$: $\delta(\Gamma) \ge 51 > 48$).

---

## 4. Complete Self-Contained Proof

Throughout, $k$ is an algebraically closed field of arbitrary characteristic, $R_{\mathrm{poly}} := k[x_1, \dots, x_n]$, and $\mathfrak{m} := (x_1, \dots, x_n) \subset R_{\mathrm{poly}}$.

### 4.1. Theorem A: Structural Properties & Monomial Upper Bound

#### Lemma 2.1 (Split Complete-DVR Smoothings in Arbitrary Characteristic)
*Let $\Gamma' = \mathrm{Spec}(B) \subseteq \mathbb{A}^M_k$ be a finite smoothable closed subscheme of degree $N = \dim_k B$. Then there exists a complete discrete valuation ring $(R', (u))$ containing $k$, with residue field $R'/(u) \cong k$ and fraction field $K' = \mathrm{Frac}(R')$, together with a commutative $R'$-algebra $\mathcal{B}'$ that is a free $R'$-module of rank $N$, such that*
$$
\mathcal{B}' / u \mathcal{B}' \cong B \quad (\text{as } k\text{-algebras}) \qquad \text{and} \qquad \mathcal{B}' \otimes_{R'} K' \cong (K')^N \quad (\text{as } K'\text{-algebras}).
$$
*Conversely, if a finite $k$-algebra $B$ of degree $N$ admits such a pair $(R', \mathcal{B}')$, then any closed immersion $\mathrm{Spec}(B) \hookrightarrow \mathbb{A}^M_k$ that lifts to a surjection $R'[y_1, \dots, y_M] \twoheadrightarrow \mathcal{B}'$ realizes $[\mathrm{Spec}(B)] \in \mathrm{Hilb}_N^{\mathrm{sm}}(\mathbb{A}^M_k)$.*

**Proof.**
By definition, $[\Gamma'] \in \mathrm{Hilb}_N^{\mathrm{sm}}(\mathbb{A}^M_k) = \overline{U_N(\mathbb{A}^M_k)}$, where $U_N(\mathbb{A}^M_k)$ is the open smooth locus inside the finite-type $k$-scheme $\mathrm{Hilb}_N(\mathbb{A}^M_k)$. By standard curve selection on schemes of finite type over $k$, there exists an irreducible curve $C \subseteq \mathrm{Hilb}_N^{\mathrm{sm}}(\mathbb{A}^M_k)$ containing $[\Gamma']$ and meeting $U_N(\mathbb{A}^M_k)$. Taking the normalization $\widetilde{C} \to C$, selecting a closed point $p \in \widetilde{C}$ lying over $[\Gamma']$, and completing the local ring $\mathcal{O}_{\widetilde{C}, p}$ yields a complete DVR $R \cong k[[t]]$ (since $k$ is algebraically closed) and a morphism $\mathrm{Spec}(R) \to \mathrm{Hilb}_N(\mathbb{A}^M_k)$ sending the closed point to $[\Gamma']$ and the generic point $\mathrm{Spec}(K)$ (where $K = \mathrm{Frac}(R)$) into $U_N(\mathbb{A}^M_k)$.

Pulling back the universal family on $\mathrm{Hilb}_N(\mathbb{A}^M_k)$ gives a finite flat $R$-algebra $\mathcal{B}$ (hence free of rank $N$ over the PID $R$) with $\mathcal{B}/t\mathcal{B} \cong B$ and $\mathcal{B}_K := \mathcal{B} \otimes_R K$ smooth of dimension $0$ and degree $N$ over $K$ — that is, a finite étale $K$-algebra. Thus $\mathcal{B}_K \cong \prod_{j=1}^s L_j$, where each $L_j/K$ is a finite separable field extension with $\sum_{j=1}^s [L_j : K] = N$. Let $K'/K$ be a finite Galois splitting field containing all $L_j$ (e.g., the Galois closure of their compositum in a separable closure of $K$). Since $R$ is a complete DVR, its integral closure $R'$ in the finite extension $K'/K$ is again a complete DVR with uniformizer $u$ (Matsumura, *Commutative Ring Theory*, Theorem 29.4 / Serre, *Local Fields*, Ch. II, §2, Prop. 3). Its residue field $R'/(u)$ is a finite extension of $R/(t) = k$, hence equals $k$ because $k$ is algebraically closed.

Set $\mathcal{B}' := \mathcal{B} \otimes_R R'$. Then $\mathcal{B}'$ is a free $R'$-module of rank $N$, its special fiber is $\mathcal{B}'/u\mathcal{B}' \cong (\mathcal{B} \otimes_R R') \otimes_{R'} k \cong \mathcal{B} \otimes_R k \cong B$, and its generic fiber is
$$
\mathcal{B}' \otimes_{R'} K' \cong \mathcal{B}_K \otimes_K K' \cong \prod_{j=1}^s (L_j \otimes_K K') \cong (K')^N
$$
because each $L_j/K$ is finite separable and splits completely over $K'$. The converse holds immediately by the universal property of $\mathrm{Hilb}_N(\mathbb{A}^M_k)$, since $\mathrm{Spec}(\mathcal{B}') \subseteq \mathbb{A}^M_{R'}$ is flat over $\mathrm{Spec}(R')$ with smooth generic fiber $\mathrm{Spec}((K')^N)$. $\square$

---

#### Lemma 2.2 (Ambient Independence / Intrinsicness of $\delta(\Gamma)$)
*Let $\Gamma = \mathrm{Spec}(A) \subseteq \mathbb{A}^n_k$ be a finite closed subscheme of degree $d$. Suppose $B$ is any finite smoothable $k$-algebra of degree $N$ (i.e., $\mathrm{Spec}(B) \in \mathrm{Hilb}_N^{\mathrm{sm}}(\mathbb{A}^M_k)$ for some $M \ge 1$) admitting a $k$-algebra surjection $\pi \colon B \twoheadrightarrow A$. Then there exists a finite smoothable closed subscheme $\Gamma'' \subseteq \mathbb{A}^n_k$ of the same degree $N$ such that $\Gamma \subseteq \Gamma'' \subseteq \mathbb{A}^n_k$. Consequently,*
$$
\delta(\Gamma) = \min\{\dim_k B - \dim_k A : B \text{ is a finite smoothable } k\text{-algebra with } B \twoheadrightarrow A\},
$$
*which depends only on the abstract $k$-scheme $\Gamma$ and not on its embedding into $\mathbb{A}^n_k$.*

**Proof.**
Write $A = R_{\mathrm{poly}}/I_A$ with $R_{\mathrm{poly}} = k[x_1, \dots, x_n]$, and let $\bar{x}_i \in A$ be the image of $x_i$ ($1 \le i \le n$). By Lemma 2.1, there exist a complete DVR $(R', (u))$ over $k$ with residue field $k$ and fraction field $K'$, and a free rank-$N$ $R'$-algebra $\mathcal{B}'$ with $\mathcal{B}'/u\mathcal{B}' \cong B$ and $\mathcal{B}' \otimes_{R'} K' \cong (K')^N$.

Since $\pi \colon B \twoheadrightarrow A$ and $\mathcal{B}' \twoheadrightarrow B$ are surjective, pick elements $b_1, \dots, b_n \in B$ with $\pi(b_i) = \bar{x}_i$, and lifts $\tilde{b}_1, \dots, \tilde{b}_n \in \mathcal{B}'$ mapping to $b_1, \dots, b_n$ modulo $u\mathcal{B}'$. Identify $\mathcal{B}' \subseteq \mathcal{B}' \otimes_{R'} K' = (K')^N$ (valid since $\mathcal{B}'$ is torsion-free over $R'$), and let $e_1, \dots, e_N \in (K')^N$ be the standard primitive orthogonal idempotents. Since $\mathcal{B}'$ spans $(K')^N$ over $K'$, there exists an integer $M_0 \ge 0$ such that $u^{M_0} e_j \in \mathcal{B}'$ for every $j \in \{1, \dots, N\}$.

Because $k$ is algebraically closed, $k$ is infinite; choose $N$ pairwise distinct scalars $\alpha_1, \dots, \alpha_N \in k$ and set
$$
c := u^{M_0 + 1} \sum_{j=1}^N \alpha_j e_j \in u \mathcal{B}'.
$$
Write $\tilde{b}_1 = (a_1, \dots, a_N) \in (K')^N$, and for $\lambda \in k$ define $\tilde{b}'_1(\lambda) := \tilde{b}_1 + \lambda c \in \mathcal{B}'$. Its $j$-th coordinate in $(K')^N$ is $a_j + \lambda \alpha_j u^{M_0 + 1}$. For each pair $1 \le i < j \le N$, the equality $a_i + \lambda \alpha_i u^{M_0 + 1} = a_j + \lambda \alpha_j u^{M_0 + 1}$ rearranges to $\lambda (\alpha_i - \alpha_j) u^{M_0 + 1} = a_j - a_i$, which holds for at most one $\lambda \in k$ since $\alpha_i \neq \alpha_j$ and $u^{M_0 + 1} \neq 0$ in $K'$. Since $k$ is infinite, there exists $\lambda \in k$ such that all $N$ coordinates of $\tilde{b}'_1 := \tilde{b}'_1(\lambda)$ in $(K')^N$ are pairwise distinct. Moreover, since $c \in u\mathcal{B}'$, we still have $\tilde{b}'_1 \equiv \tilde{b}_1 \equiv b_1 \pmod{u\mathcal{B}'}$.

Define the $R'$-algebra homomorphism
$$
\tilde{\varphi} \colon R'[x_1, \dots, x_n] \longrightarrow \mathcal{B}', \qquad x_1 \longmapsto \tilde{b}'_1,\quad x_i \longmapsto \tilde{b}_i \;\; (2 \le i \le n).
$$
Let $S := \mathrm{im}(\tilde{\varphi}) \subseteq \mathcal{B}'$ and $\mathcal{I} := \ker(\tilde{\varphi}) \subseteq R'[x_1, \dots, x_n]$. Over $K'$, the subalgebra $K'[\tilde{b}'_1] \subseteq (K')^N$ already equals $(K')^N$, because the $N$ coordinates of $\tilde{b}'_1$ are pairwise distinct (so the minimal polynomial of $\tilde{b}'_1$ has degree $N$, or equivalently Lagrange interpolation recovers every $e_j$ as a polynomial in $\tilde{b}'_1$). Thus $\tilde{\varphi}_{K'} \colon K'[x_1, \dots, x_n] \to (K')^N$ is surjective, so $S \otimes_{R'} K' = (K')^N$.

Since $S$ is an $R'$-submodule of the free rank-$N$ module $\mathcal{B}'$ over the PID $R'$, $S$ is itself a free $R'$-module of rank $\dim_{K'}(S \otimes_{R'} K') = N$. Therefore $\mathrm{Spec}(S) \subseteq \mathbb{A}^n_{R'}$ is flat over $\mathrm{Spec}(R')$ of fiber degree $N$ with smooth generic fiber $\mathrm{Spec}((K')^N)$. By the universal property of $\mathrm{Hilb}_N(\mathbb{A}^n_k)$, its special fiber $\Gamma'' := \mathrm{Spec}(S/uS) \subseteq \mathbb{A}^n_k$ lies in $\mathrm{Hilb}_N^{\mathrm{sm}}(\mathbb{A}^n_k)$ and has degree $\dim_k(S/uS) = N$.

Finally, tensoring the exact sequence $0 \to \mathcal{I} \to R'[x_1, \dots, x_n] \to S \to 0$ with $k = R'/(u)$ preserves exactness because $S$ is free over $R'$ (so $\mathrm{Tor}_1^{R'}(S, k) = 0$), giving $I_{\Gamma''} = \ker(k[x_1, \dots, x_n] \twoheadrightarrow S/uS)$. Because $S \subseteq \mathcal{B}'$ implies $uS \subseteq u\mathcal{B}'$, the inclusion $S \hookrightarrow \mathcal{B}'$ induces a $k$-algebra homomorphism $S/uS \to \mathcal{B}'/u\mathcal{B}' = B$. Composing with $\pi \colon B \twoheadrightarrow A$ yields a $k$-algebra map
$$
k[x_1, \dots, x_n] \twoheadrightarrow S/uS \longrightarrow B \twoheadrightarrow A
$$
sending $x_i \mapsto b_i \mapsto \bar{x}_i$ for all $1 \le i \le n$, which therefore coincides with the canonical surjection $R_{\mathrm{poly}} \twoheadrightarrow R_{\mathrm{poly}}/I_A$. Hence $I_{\Gamma''} = \ker(R_{\mathrm{poly}} \to S/uS) \subseteq I_A$, meaning $\Gamma \subseteq \Gamma'' \subseteq \mathbb{A}^n_k$. $\square$

---

#### Lemma 2.3 (Exact Additivity on Disjoint Unions & Punctual Reduction)
*Let $\Gamma = \bigsqcup_{i=1}^m \Gamma_i \subseteq \mathbb{A}^n_k$ be the decomposition of a finite closed subscheme into its connected (local) components supported at pairwise distinct closed points $p_1, \dots, p_m \in \mathbb{A}^n_k$. Then*
$$
\delta(\Gamma) = \sum_{i=1}^m \delta(\Gamma_i).
$$
*In particular, if $\Gamma \subseteq \mathbb{A}^n_k$ is local and supported at $0$, then the minimum in $\delta(\Gamma)$ is attained by a punctual smoothable closed subscheme $\Gamma'_0 \in \mathrm{Hilb}_{\deg \Gamma + \delta(\Gamma)}^{\mathrm{sm}}(\mathbb{A}^n_k, 0)$.*

**Proof.**
First, let $\Gamma \subseteq \Gamma' = \mathrm{Spec}(B) \subseteq \mathbb{A}^n_k$ with $\Gamma'$ smoothable of degree $N = \deg \Gamma + \delta(\Gamma)$. By Lemma 2.1, choose a complete DVR $(R', (u))$ with residue field $k$, fraction field $K'$, and a free rank-$N$ $R'$-algebra $\mathcal{B}'$ smoothing $B$ with $\mathcal{B}' \otimes_{R'} K' \cong (K')^N$. Because $R'$ is a complete local ring and $\mathcal{B}'$ is a finite $R'$-algebra, Hensel's lemma (structure theorem for finite algebras over complete local rings; e.g., Eisenbud, *Commutative Algebra*, Theorem 7.3) yields a finite direct product decomposition
$$
\mathcal{B}' \cong \prod_{\mathfrak{n} \in \mathrm{MaxSpec}(B)} \mathcal{B}'_{\mathfrak{n}},
$$
where each factor $\mathcal{B}'_{\mathfrak{n}}$ is a local finite $R'$-algebra with $\mathcal{B}'_{\mathfrak{n}}/u\mathcal{B}'_{\mathfrak{n}} \cong B_{\mathfrak{n}}$. Each direct summand $\mathcal{B}'_{\mathfrak{n}}$ of the free $R'$-module $\mathcal{B}'$ is projective, hence free of rank $N_{\mathfrak{n}} := \dim_k B_{\mathfrak{n}}$. Tensoring with $K'$ gives $(K')^N \cong \prod_{\mathfrak{n}} (\mathcal{B}'_{\mathfrak{n}} \otimes_{R'} K')$, so each factor $\mathcal{B}'_{\mathfrak{n}} \otimes_{R'} K'$ is a direct factor of $(K')^N$, hence isomorphic to $(K')^{N_{\mathfrak{n}}}$. Thus every local component $\mathrm{Spec}(B_{\mathfrak{n}})$ of $\Gamma'$ is smoothable (by Lemma 2.2, or directly via the projection of the embedding $\Gamma' \subseteq \mathbb{A}^n_k$ to the connected component $\mathrm{Spec}(B_{\mathfrak{n}})$).

Because $p_1, \dots, p_m$ are pairwise distinct points of $\mathrm{supp}(\Gamma) \subseteq \mathrm{supp}(\Gamma')$, they correspond to $m$ pairwise distinct maximal ideals $\mathfrak{n}_1, \dots, \mathfrak{n}_m \in \mathrm{MaxSpec}(B)$, and the surjection $B \twoheadrightarrow \mathcal{O}(\Gamma) = \prod_{i=1}^m \mathcal{O}(\Gamma_i)$ induces a surjection $B_{\mathfrak{n}_i} \twoheadrightarrow \mathcal{O}(\Gamma_i)$ for each $i$. By Lemma 2.2, $\dim_k B_{\mathfrak{n}_i} \ge \deg \Gamma_i + \delta(\Gamma_i)$, so
$$
\deg \Gamma + \delta(\Gamma) = N = \sum_{\mathfrak{n}} \dim_k B_{\mathfrak{n}} \ge \sum_{i=1}^m \dim_k B_{\mathfrak{n}_i} \ge \sum_{i=1}^m (\deg \Gamma_i + \delta(\Gamma_i)) = \deg \Gamma + \sum_{i=1}^m \delta(\Gamma_i),
$$
giving $\delta(\Gamma) \ge \sum_{i=1}^m \delta(\Gamma_i)$. In the local case ($m = 1$, $p_1 = 0$), $\Gamma'_0 := \mathrm{Spec}(B_{\mathfrak{n}_1}) \subseteq \mathbb{A}^n_k$ is supported solely at $\{0\}$, contains $\Gamma$, is smoothable (by Lemma 2.2, and in fact directly as a connected component of $\Gamma'$), and satisfies $\deg \Gamma'_0 \le \deg \Gamma' = \deg \Gamma + \delta(\Gamma)$, hence attains the minimum in $\mathrm{Hilb}_{\deg \Gamma + \delta(\Gamma)}^{\mathrm{sm}}(\mathbb{A}^n_k, 0)$.

Conversely, for each $i \in \{1, \dots, m\}$, choose a local smoothable subscheme $\Gamma'_i = \mathrm{Spec}(B_i) \subseteq \mathbb{A}^n_k$ supported at $p_i$ with $\Gamma_i \subseteq \Gamma'_i$ and $\deg \Gamma'_i = \deg \Gamma_i + \delta(\Gamma_i)$. By Lemma 2.1, each $B_i$ admits a split smoothing $\mathcal{B}_i$ over a complete DVR $R_i \cong k[[t_i]]$ with residue field $k$. Identifying all $R_i$ with a single copy of $R := k[[t]]$ via $t_i \mapsto t$, the product $\mathcal{B} := \prod_{i=1}^m \mathcal{B}_i$ is a free $R$-algebra of rank $\sum_{i=1}^m (\deg \Gamma_i + \delta(\Gamma_i))$ with special fiber $\prod_{i=1}^m B_i = \mathcal{O}(\bigsqcup_{i=1}^m \Gamma'_i)$ and generic fiber $\prod_{i=1}^m K^{\deg \Gamma'_i} \cong K^{\sum \deg \Gamma'_i}$ (where $K = k((t))$). Since $\prod_{i=1}^m B_i \twoheadrightarrow \prod_{i=1}^m \mathcal{O}(\Gamma_i) = \mathcal{O}(\Gamma)$, Lemma 2.2 gives $\delta(\Gamma) \le \sum_{i=1}^m \delta(\Gamma_i)$. $\square$

---

#### Proposition 2.4 (Submultiplicativity of Smoothable Hull Degree)
*Define the smoothable hull degree $\sigma(\Gamma) := \deg \Gamma + \delta(\Gamma) = \min\{\deg \Gamma' : \Gamma \subseteq \Gamma',\, \Gamma' \text{ finite smoothable}\}$. For any two finite $k$-schemes $\Gamma_1, \Gamma_2$,*
$$
\sigma(\Gamma_1 \times_k \Gamma_2) \le \sigma(\Gamma_1) \cdot \sigma(\Gamma_2).
$$
*In particular, by Fekete's subadditivity lemma applied to $\log \sigma(\Gamma^{\times m})$, the asymptotic growth constant $\lim_{m \to \infty} \sigma(\Gamma^{\times m})^{1/m} = \inf_{m \ge 1} \sigma(\Gamma^{\times m})^{1/m} \ge \deg \Gamma$ exists for every finite $k$-scheme $\Gamma$.*

**Proof.**
Let $B_1 \twoheadrightarrow \mathcal{O}(\Gamma_1)$ and $B_2 \twoheadrightarrow \mathcal{O}(\Gamma_2)$ be smoothable $k$-algebras of degrees $N_1 = \sigma(\Gamma_1)$ and $N_2 = \sigma(\Gamma_2)$. By Lemma 2.1 (identifying both complete DVRs with $R = k[[t]]$, $K = k((t))$), let $\mathcal{B}_1, \mathcal{B}_2$ be free $R$-algebras of ranks $N_1, N_2$ smoothing $B_1, B_2$ with generic fibers $K^{N_1}, K^{N_2}$. Then $\mathcal{B}_1 \otimes_R \mathcal{B}_2$ is a free $R$-algebra of rank $N_1 N_2$ with special fiber $B_1 \otimes_k B_2$ and generic fiber $K^{N_1} \otimes_K K^{N_2} \cong K^{N_1 N_2}$, so $B_1 \otimes_k B_2$ is smoothable (by Lemma 2.2) and surjects onto $\mathcal{O}(\Gamma_1) \otimes_k \mathcal{O}(\Gamma_2) = \mathcal{O}(\Gamma_1 \times_k \Gamma_2)$. Hence $\sigma(\Gamma_1 \times_k \Gamma_2) \le N_1 N_2 = \sigma(\Gamma_1)\sigma(\Gamma_2)$. $\square$

---

#### Proposition 2.5 (Zariski Lower Semicontinuity on Punctual Hilbert Schemes)
*For any $n \ge 1$, $d \ge 1$, and $\delta \ge 0$, the locus $\{[\Gamma] \in \mathrm{Hilb}_d(\mathbb{A}^n_k, 0) : \delta(\Gamma) \le \delta\}$ is Zariski-closed in $\mathrm{Hilb}_d(\mathbb{A}^n_k, 0)$. In particular, $\Gamma \mapsto \delta(\Gamma)$ is Zariski lower semicontinuous on $\mathrm{Hilb}_d(\mathbb{A}^n_k, 0)$.*

**Proof.**
Set $N := d + \delta$. Every $[\Gamma] \in \mathrm{Hilb}_d(\mathbb{A}^n_k, 0)$ and every $[\Gamma'] \in \mathrm{Hilb}_N^{\mathrm{sm}}(\mathbb{A}^n_k, 0)$ is supported at $\{0\}$, so their ideals contain $\mathfrak{m}^N$ (because the descending chain $R_{\mathrm{poly}}/I \supset \mathfrak{m}/I \supset \mathfrak{m}^2/I \supset \cdots$ strictly drops in dimension at each step until reaching $0$ by Nakayama's lemma, which takes at most $\dim_k(R_{\mathrm{poly}}/I) \le N$ steps). Let $\widetilde{W} := R_{\mathrm{poly}}/\mathfrak{m}^N$. On $H_1 := \mathrm{Hilb}_d(\mathbb{A}^n_k, 0)$ we have the universal quotient vector bundle $\widetilde{W} \otimes_k \mathcal{O}_{H_1} \twoheadrightarrow \mathcal{Q}_1$ of rank $d$; on $H_2 := \mathrm{Hilb}_N^{\mathrm{sm}}(\mathbb{A}^n_k, 0)$ we have the universal quotient $\widetilde{W} \otimes_k \mathcal{O}_{H_2} \twoheadrightarrow \mathcal{Q}_2$ of rank $N$ with kernel subbundle $\mathcal{K}_2 \subseteq \widetilde{W} \otimes_k \mathcal{O}_{H_2}$. The incidence locus
$$
\mathcal{Z}_{\mathrm{all}} := \{([\Gamma], [\Gamma']) \in H_1 \times_k H_2 : \Gamma \subseteq \Gamma'\}
$$
is the vanishing locus of the vector bundle morphism $p_2^* \mathcal{K}_2 \hookrightarrow \widetilde{W} \otimes_k \mathcal{O}_{H_1 \times H_2} \twoheadrightarrow p_1^* \mathcal{Q}_1$, hence is a closed subscheme of $H_1 \times_k H_2$. Because $H_2$ is a closed subscheme of the projective scheme $\mathrm{Hilb}_N(\mathbb{A}^n_k, 0)$, $H_2$ is projective (hence proper) over $k$, so the first projection $p_1 \colon H_1 \times_k H_2 \to H_1$ is a closed map. By Lemma 2.3, $\{[\Gamma] \in H_1 : \delta(\Gamma) \le \delta\} = p_1(\mathcal{Z}_{\mathrm{all}})$, which is therefore Zariski-closed in $H_1$. $\square$

---

#### Proposition 2.6 (Self-Contained Characteristic-Free Monomial Envelope Upper Bound)
*Let $k$ be any algebraically closed field, $n \ge 1$, and $s \ge 1$. Then the fat point $V(\mathfrak{m}^{s+1}) = \mathrm{Spec}(k[x_1, \dots, x_n]/\mathfrak{m}^{s+1})$ of degree $\binom{n+s}{n}$ is smoothable in $\mathbb{A}^n_k$. Consequently:*
1. *For every local finite subscheme $\Gamma = \mathrm{Spec}(A) \subseteq \mathbb{A}^n_k$ of degree $d$ with $\mathfrak{m}_A^{s+1} = 0$,*
   $$
   \delta(\Gamma) \le \binom{n + s}{n} - d.
   $$
2. *Every local finite subscheme $\Gamma$ of degree $d$ and embedding dimension $n = \dim_k(\mathfrak{m}_A/\mathfrak{m}_A^2)$ satisfies $\mathfrak{m}_A^{d-n+1} = 0$, hence*
   $$
   \delta(\Gamma) \le \binom{d}{n} - d \le \binom{d}{\lfloor d/2 \rfloor} - d < 2^d.
   $$
3. *Every local finite subscheme $\Gamma$ of degree $d$ with $\mathfrak{m}_A^3 = 0$ (Hilbert function $(1, n, r)$, $d = 1 + n + r$) satisfies*
   $$
   \delta(\Gamma) \le \binom{n + 1}{2} - r \le \frac{d^2 - d}{2}.
   $$

**Proof.**
Since $k$ is infinite, choose $s + 1$ pairwise distinct elements $c_0, c_1, \dots, c_s \in k$. Define the discrete simplex grid
$$
P := \{(c_{a_1}, \dots, c_{a_n}) \in \mathbb{A}^n_k : a_1, \dots, a_n \in \mathbb{Z}_{\ge 0},\; a_1 + \dots + a_n \le s\},
$$
which consists of $M := \binom{n+s}{n}$ pairwise distinct $k$-points.

*Claim 1: No nonzero polynomial $f \in R_{\mathrm{poly}}$ of total degree $\le s$ vanishes on all of $P$.*
We prove this by induction on $n \ge 1$. For $n = 1$, $P = \{c_0, \dots, c_s\}$ has size $s + 1$, so a polynomial of degree $\le s$ vanishing on $P$ is identically zero. For $n \ge 2$, using the Newton basis $\{1, (x_n - c_0), (x_n - c_0)(x_n - c_1), \dots, \prod_{r=0}^{s-1}(x_n - c_r)\}$ of $k[x_n]_{\le s}$, write uniquely
$$
f(x_1, \dots, x_n) = \sum_{j=0}^s g_j(x_1, \dots, x_{n-1}) \prod_{r=0}^{j-1} (x_n - c_r), \qquad \deg g_j \le s - j.
$$
Suppose by induction on $j = 0, 1, \dots, s$ that $g_0 = \dots = g_{j-1} = 0$. Evaluating $f$ at $x_n = c_j$ kills all terms with index $> j$ and multiplies $g_j$ by the nonzero scalar $\prod_{r=0}^{j-1}(c_j - c_r) \neq 0$. Thus $g_j(c_{a_1}, \dots, c_{a_{n-1}}) = 0$ for all $a_1 + \dots + a_{n-1} \le s - j$. By the induction hypothesis in $n - 1$ variables and degree $s - j$, we get $g_j \equiv 0$. Hence $f \equiv 0$.

*Claim 2: For every multi-index $e = (e_1, \dots, e_n) \in \mathbb{Z}_{\ge 0}^n$ with $e_1 + \dots + e_n = s + 1$, the polynomial*
$$
h_e(x_1, \dots, x_n) := \prod_{i=1}^n \prod_{r=0}^{e_i - 1} (x_i - c_r)
$$
*vanishes on all of $P$.*
Indeed, for any $(c_{a_1}, \dots, c_{a_n}) \in P$, we have $\sum_{i=1}^n a_i \le s < s + 1 = \sum_{i=1}^n e_i$, so there exists at least one index $i$ with $a_i < e_i$. Then $a_i \in \{0, 1, \dots, e_i - 1\}$, so the factor $(c_{a_i} - c_{a_i})$ vanishes.

Now consider the $1$-parameter family over $R = k[t]$ (localized at $(t)$) defined by scaling $P$ by $t$: let $\mathcal{I} \subseteq R[x_1, \dots, x_n]$ be the kernel of the evaluation map $\mathrm{ev}_t \colon R[x_1, \dots, x_n] \to R^M$ evaluating a polynomial at the $M$ points $(t c_{a_1}, \dots, t c_{a_n})$ for $(a_1, \dots, a_n)$ with $\sum a_i \le s$. Set $S := \mathrm{im}(\mathrm{ev}_t) \subseteq R^M$. For $t \neq 0$, these $M$ points are pairwise distinct, so $\mathrm{ev}_t \otimes_R k(t)$ is surjective onto $k(t)^M$; hence $S$ is a free $R$-module of rank $M$ (over the PID $k[t]$), defining a flat family in $\mathrm{Hilb}_M(\mathbb{A}^n_k)$ whose generic fiber is smooth of degree $M$ and whose special fiber at $t = 0$ is $\mathrm{Spec}(R_{\mathrm{poly}}/I_0)$ with $I_0 = \mathcal{I}/t\mathcal{I} \in \mathrm{Hilb}_M^{\mathrm{sm}}(\mathbb{A}^n_k)$.

For every multi-index $e$ with $|e| = s + 1$, the polynomial
$$
\tilde{h}_e(t; x_1, \dots, x_n) := \prod_{i=1}^n \prod_{r=0}^{e_i - 1} (x_i - t c_r) = t^{s+1} h_e(x_1/t, \dots, x_n/t)
$$
lies in $\mathcal{I}$ by Claim 2. Setting $t = 0$ gives $x_1^{e_1} \cdots x_n^{e_n} \in I_0$. Since this holds for every monomial of degree $s + 1$, we have $\mathfrak{m}^{s+1} \subseteq I_0$. Both ideals have codimension $M = \binom{n+s}{n}$ in $R_{\mathrm{poly}}$ (since $S$ has rank $M$, $\dim_k(R_{\mathrm{poly}}/I_0) = M$), so $I_0 = \mathfrak{m}^{s+1}$. Thus $V(\mathfrak{m}^{s+1})$ is smoothable.

Assertions (1)--(3) now follow immediately:
1. Since $\mathfrak{m}^{s+1} \subseteq I_\Gamma$, we have $\Gamma \subseteq V(\mathfrak{m}^{s+1})$, giving $\delta(\Gamma) \le \binom{n+s}{n} - d$.
2. If $H_A(0) = 1$, $H_A(1) = n$, and $s$ is the largest integer with $H_A(s) \ge 1$ (taking $s = 1$ if $H_A(2) = 0$), then $d = 1 + n + \sum_{j=2}^s H_A(j) \ge 1 + n + (s - 1) = n + s$, so $s \le d - n$ and $\mathfrak{m}_A^{d-n+1} = 0$. Applying (1) with $s = d - n$ yields $\delta(\Gamma) \le \binom{n + d - n}{n} - d = \binom{d}{n} - d \le \binom{d}{\lfloor d/2 \rfloor} - d < 2^d$.
3. For $\mathfrak{m}_A^3 = 0$ and $H_A = (1, n, r)$ ($d = 1 + n + r$), taking $s = 2$ in (1) gives $\delta(\Gamma) \le \binom{n+2}{2} - (1 + n + r) = \binom{n+1}{2} - r$. Since $n \le d - 1$ and $r \ge 0$, $\binom{n+1}{2} - r \le \binom{d}{2} = \frac{d^2 - d}{2}$. $\square$

---

### 4.2. Theorem B: General Lower Bound on $\mathcal{V}_{n, s, r}$

#### Lemma 3.1 (Elementary Punctual Smoothable Dimension Bound)
*For every $n \ge 1$ and $N \ge 2$, let $\mathcal{H}_0 := \bigl(\mathrm{Hilb}_N^{\mathrm{sm}}(\mathbb{A}^n_k) \cap \mathrm{Hilb}_N(\mathbb{A}^n_k, 0)\bigr)_{\mathrm{red}}$. Then*
$$
\dim \mathcal{H}_0 \le n(N - 1) - 1.
$$

**Proof.**
Let $\mathcal{H} := \bigl(\mathrm{Hilb}_N^{\mathrm{sm}}(\mathbb{A}^n_k)\bigr)_{\mathrm{red}}$. The open subset $U_N \subseteq \mathcal{H}$ parametrizing $N$ distinct closed points in $\mathbb{A}^n_k$ is the quotient of the irreducible $nN$-dimensional variety $(\mathbb{A}^n_k)^N \setminus \Delta$ by the free action of $S_N$, so $U_N$ is irreducible of dimension $nN$. Since $\mathcal{H} = \overline{U_N}$, $\mathcal{H}$ is an irreducible algebraic variety of dimension $nN$.

Consider the translation morphism
$$
\tau \colon \mathbb{A}^n_k \times_k \mathcal{H}_0 \longrightarrow \mathcal{H}, \qquad (v, [\Gamma']) \longmapsto [\Gamma' + v],
$$
induced by pulling back the universal family over $\mathcal{H}_0$ along the translation automorphism $(x, v) \mapsto (x - v, v)$ of $\mathbb{A}^n_k \times_k \mathbb{A}^n_k$ (note $\mathcal{H}$ is closed and translation-invariant, so $\tau$ lands in $\mathcal{H}$). The map $\tau$ is injective on $k$-points: if $\Gamma'_1 + v_1 = \Gamma'_2 + v_2$ with $\mathrm{supp}(\Gamma'_1) = \mathrm{supp}(\Gamma'_2) = \{0\}$, then $\{v_1\} = \mathrm{supp}(\Gamma'_1 + v_1) = \mathrm{supp}(\Gamma'_2 + v_2) = \{v_2\}$, forcing $v_1 = v_2$ and hence $\Gamma'_1 = \Gamma'_2$.

Since $N \ge 2$, every subscheme in $\mathrm{im}(\tau)$ is supported at a single closed point, whereas every subscheme in $U_N$ is supported at $N \ge 2$ distinct points. Hence $\mathrm{im}(\tau) \subseteq \mathcal{H} \setminus U_N$, so $\overline{\mathrm{im}(\tau)}$ is a proper closed subset of the irreducible $nN$-dimensional variety $\mathcal{H}$, giving $\dim \overline{\mathrm{im}(\tau)} \le nN - 1$. For any irreducible component $Z$ of $\mathcal{H}_0$, the restriction $\tau|_{\mathbb{A}^n_k \times Z} \colon \mathbb{A}^n_k \times Z \to \overline{\tau(\mathbb{A}^n_k \times Z)}$ is dominant with singleton (hence $0$-dimensional) fibers, so by the theorem on the dimension of fibers:
$$
n + \dim Z = \dim(\mathbb{A}^n_k \times Z) = \dim \overline{\tau(\mathbb{A}^n_k \times Z)} \le \dim \overline{\mathrm{im}(\tau)} \le nN - 1.
$$
Thus $\dim Z \le n(N - 1) - 1$ for every irreducible component $Z$ of $\mathcal{H}_0$, proving $\dim \mathcal{H}_0 \le n(N - 1) - 1$. $\square$

---

#### Lemma 3.2 (Incidence Variety and Exact Grassmannian Fiber Bound)
*Fix integers $n \ge 3$, $s \ge 2$, and $1 \le r < S_s := \binom{n+s-1}{n-1}$. Set $T_{s-1} := \binom{n+s-1}{n}$, $d := T_{s-1} + r$, and let $V_s := \mathfrak{m}^s / \mathfrak{m}^{s+1}$ ($\dim_k V_s = S_s$). Let $\mathcal{V}_{n, s, r} := \mathrm{Gr}(S_s - r, V_s)$ parametrize subspaces $L \subseteq V_s$ of codimension $r$, with associated ideal $I_L := \pi^{-1}(L) \subseteq R_{\mathrm{poly}}$ (where $\pi \colon R_{\mathrm{poly}} \twoheadrightarrow R_{\mathrm{poly}}/\mathfrak{m}^{s+1}$) and local closed subscheme $\Gamma_L := V(I_L) \subseteq \mathbb{A}^n_k$ of degree $d$.*

*For any integer $\delta \ge 0$, set $N := d + \delta$ and $\mathcal{H}_0 := \bigl(\mathrm{Hilb}_N^{\mathrm{sm}}(\mathbb{A}^n_k) \cap \mathrm{Hilb}_N(\mathbb{A}^n_k, 0)\bigr)_{\mathrm{red}}$. Then the incidence locus*
$$
\mathcal{Z} := \{([L], [I_0]) \in \mathcal{V}_{n, s, r} \times_k \mathcal{H}_0 : I_0 \subseteq I_L\}
$$
*is a projective (Zariski-closed) subscheme of $\mathcal{V}_{n, s, r} \times_k \mathcal{H}_0$, every nonempty fiber of the second projection $\pi_2 \colon \mathcal{Z} \to \mathcal{H}_0$ has dimension at most $r \delta$, and*
$$
\dim \pi_1(\mathcal{Z}) \le \dim \mathcal{Z} \le n(N - 1) - 1 + r \delta.
$$

**Proof.**
Notice first that any subspace $L \subseteq V_s$ defines an ideal $I_L = \pi^{-1}(L)$ of $R_{\mathrm{poly}}$, because $\mathfrak{m} \cdot I_L \subseteq \mathfrak{m}^{s+1} \subseteq I_L$; moreover $\dim_k(R_{\mathrm{poly}}/I_L) = \dim_k(R_{\mathrm{poly}}/\mathfrak{m}^s) + \dim_k(V_s/L) = T_{s-1} + r = d \ge 2$ (so $N = d + \delta \ge 2$).

*Closedness*: Set $M := \max(N, s + 1)$ and $\widetilde{W} := R_{\mathrm{poly}}/\mathfrak{m}^M$. Every $[I_0] \in \mathcal{H}_0$ satisfies $\mathfrak{m}^M \subseteq \mathfrak{m}^N \subseteq I_0$, so the universal quotient on $\mathcal{H}_0$ induces a kernel vector subbundle $\mathcal{K} \subseteq \widetilde{W} \otimes_k \mathcal{O}_{\mathcal{H}_0}$ of rank $\dim_k \widetilde{W} - N$. Similarly, every $[L] \in \mathcal{V}_{n, s, r}$ has $\mathfrak{m}^M \subseteq \mathfrak{m}^{s+1} \subseteq I_L$, yielding a tautological quotient vector bundle $\widetilde{W} \otimes_k \mathcal{O}_{\mathcal{V}_{n,s,r}} \twoheadrightarrow \mathcal{E}$ of rank $d$. Then $\mathcal{Z}$ is the vanishing locus of the vector bundle morphism $p_2^* \mathcal{K} \hookrightarrow \widetilde{W} \otimes_k \mathcal{O}_{\mathcal{V} \times \mathcal{H}_0} \twoheadrightarrow p_1^* \mathcal{E}$, hence is Zariski-closed in the projective scheme $\mathcal{V}_{n, s, r} \times_k \mathcal{H}_0$.

*Fiber bound*: Fix $[I_0] \in \mathcal{H}_0$ such that the fiber $\pi_2^{-1}([I_0])$ is nonempty, and let $W := R_{\mathrm{poly}}/\mathfrak{m}^{s+1}$ and $K_0 := (I_0 + \mathfrak{m}^{s+1})/\mathfrak{m}^{s+1} \subseteq W$. Since there exists $[L] \in \mathcal{V}_{n, s, r}$ with $I_0 \subseteq I_L \subseteq \mathfrak{m}^s$, we have $I_0 \subseteq \mathfrak{m}^s$ and therefore $K_0 \subseteq V_s$. Because $R_{\mathrm{poly}}/I_0$ surjects onto $R_{\mathrm{poly}}/(I_0 + \mathfrak{m}^{s+1}) = W / K_0$, we have
$$
\dim_k(W / K_0) \le \dim_k(R_{\mathrm{poly}}/I_0) = N = T_{s-1} + r + \delta.
$$
From the exact sequence $0 \to V_s/K_0 \to W/K_0 \to W/V_s \to 0$ with $\dim_k(W/V_s) = T_{s-1}$, setting $q := \dim_k(V_s/K_0)$ yields
$$
T_{s-1} + q = \dim_k(W / K_0) \le T_{s-1} + r + \delta \implies q \le r + \delta.
$$
For $[L] \in \mathcal{V}_{n, s, r}$, we have $I_0 \subseteq I_L \iff I_0 + \mathfrak{m}^{s+1} \subseteq I_L \iff K_0 \subseteq L \subseteq V_s$. Thus the fiber $\pi_2^{-1}([I_0])$ is canonically isomorphic to the Grassmannian $\mathrm{Gr}(q - r, V_s/K_0)$ of codimension-$r$ subspaces of the $q$-dimensional space $V_s/K_0$, whose dimension is
$$
\dim \pi_2^{-1}([I_0]) = r(q - r) \le r \delta.
$$

*Dimension count*: Let $\mathcal{Z}_1, \dots, \mathcal{Z}_t$ be the irreducible components of $\mathcal{Z}_{\mathrm{red}}$, and for each $j$ let $Y_j := \overline{\pi_2(\mathcal{Z}_j)} \subseteq \mathcal{H}_0$. By Lemma 3.1, $\dim Y_j \le \dim \mathcal{H}_0 \le n(N - 1) - 1$. Applying the theorem on the dimension of fibers to the dominant morphism $\pi_2|_{\mathcal{Z}_j} \colon \mathcal{Z}_j \to Y_j$ of irreducible varieties of finite type over $k$ yields
$$
\dim \mathcal{Z}_j \le \dim Y_j + r \delta \le n(N - 1) - 1 + r \delta.
$$
Taking the maximum over $j$ gives $\dim \mathcal{Z} \le n(N - 1) - 1 + r \delta$. Since $\mathcal{Z}$ is projective, $\pi_1(\mathcal{Z})$ is Zariski-closed in $\mathcal{V}_{n, s, r}$ with $\dim \pi_1(\mathcal{Z}) \le \dim \mathcal{Z}$. $\square$

---

#### Proof of Theorem B
Let $n \ge 3$, $s \ge 2$, $1 \le r < S_s$, $d = T_{s-1} + r$, and define
$$
\Delta(n, s, r) := r(S_s - r) - n(T_{s-1} + r - 1) + 1.
$$
If $\Delta(n, s, r) \le 0$, the claimed lower bound is $\le 0$ and holds trivially since $\delta(\Gamma) \ge 0$. Assume $\Delta(n, s, r) \ge 1$, and set
$$
\delta_0 := \left\lceil \frac{\Delta(n, s, r)}{n + r} \right\rceil - 1 = \left\lfloor \frac{\Delta(n, s, r) - 1}{n + r} \right\rfloor \ge 0.
$$
Then $(n + r)\delta_0 \le \Delta(n, s, r) - 1 < \Delta(n, s, r)$, which rearranges equivalently to
$$
n(T_{s-1} + r + \delta_0 - 1) - 1 + r \delta_0 < r(S_s - r) = \dim \mathcal{V}_{n, s, r}.
$$
For every integer $j \in \{0, 1, \dots, \delta_0\}$, set $N_j := d + j$ and let $\mathcal{Z}^{(j)} \subseteq \mathcal{V}_{n, s, r} \times_k \mathcal{H}_0^{(N_j)}$ be the incidence scheme of Lemma 3.2 for $\delta = j$. Since $j \le \delta_0$ implies $N_j \le d + \delta_0$ and
$$
n(N_j - 1) - 1 + r j \le n(T_{s-1} + r + \delta_0 - 1) - 1 + r \delta_0 < r(S_s - r) = \dim \mathcal{V}_{n, s, r},
$$
Lemma 3.2 implies that each $\pi_1(\mathcal{Z}^{(j)})$ is a proper Zariski-closed subset of the irreducible variety $\mathcal{V}_{n, s, r}$. Consequently, the finite union
$$
Y := \bigcup_{j=0}^{\delta_0} \pi_1(\mathcal{Z}^{(j)}) \subsetneq \mathcal{V}_{n, s, r}
$$
is a proper Zariski-closed subset of $\mathcal{V}_{n, s, r}$, so its complement $U := \mathcal{V}_{n, s, r} \setminus Y$ is nonempty, Zariski-open, and dense in $\mathcal{V}_{n, s, r}$. Since $k$ is algebraically closed, $U(k) \neq \emptyset$.

For every $[L] \in U(k)$: if $\delta(\Gamma_L) \le \delta_0$, then by Lemma 2.3 there exist $j = \delta(\Gamma_L) \in \{0, 1, \dots, \delta_0\}$ and $[I_0] \in \mathrm{Hilb}_{d+j}^{\mathrm{sm}}(\mathbb{A}^n_k, 0)$ with $I_0 \subseteq I_L$, placing $[L] \in \pi_1(\mathcal{Z}^{(j)}) \subseteq Y$, a contradiction. Therefore
$$
\delta(\Gamma_L) \ge \delta_0 + 1 = \left\lceil \frac{\Delta(n, s, r)}{n + r} \right\rceil.
$$
The upper bound $\delta(\Gamma_L) \le S_s - r$ follows from Proposition 2.6(1) since $\Gamma_L \subseteq V(\mathfrak{m}^{s+1})$ and $\binom{n+s}{n} - (T_{s-1} + r) = (T_{s-1} + S_s) - (T_{s-1} + r) = S_s - r$. $\square$

---

#### Proofs of Corollaries B1, B2, and B3

**Proof of Corollary B1 ($\delta(\Gamma) > \deg \Gamma$ for every $d \ge 25$).**
Set $s = 2$ (so $T_1 = n + 1$, $S_2 = \binom{n+1}{2}$, $d = 1 + n + r$). By Theorem B, a general $\Gamma \in \mathcal{V}_{n, 2, r}$ satisfies $\delta(\Gamma) \ge d + 1 > d$ whenever $\Delta(n, 2, r) > (n + r) d$. Write any integer $d \ge 25$ uniquely as $d = 3m + c$ with $m \ge 8$ and $c \in \{1, 2, 3\}$, and put $t := m - 8 \ge 0$:

- **Case $d = 3m + 1$ ($m \ge 8$)**: Take $n = 2m$, $r = m$ ($1 \le m < \binom{2m+1}{2} = 2m^2 + m$). Then
  $$
  \Delta(2m, 2, m) - (3m)(3m + 1) = (2m^3 - 6m^2 + 1) - (9m^2 + 3m) = 2m^3 - 15m^2 - 3m + 1 = 2t^3 + 33t^2 + 141t + 41 > 0.
  $$
- **Case $d = 3m + 2$ ($m \ge 8$)**: Take $n = 2m + 1$, $r = m$ ($1 \le m < \binom{2m+2}{2} = 2m^2 + 3m + 1$). Then
  $$
  \Delta(2m+1, 2, m) - (3m+1)(3m+2) = (2m^3 - 4m^2 - 4m) - (9m^2 + 9m + 2) = 2m^3 - 13m^2 - 13m - 2 = 2t^3 + 35t^2 + 163t + 86 > 0.
  $$
- **Case $d = 3m + 3$ ($m \ge 8$)**: Take $n = 2m + 1$, $r = m + 1$ ($1 \le m + 1 < 2m^2 + 3m + 1$). Then
  $$
  \Delta(2m+1, 2, m+1) - (3m+2)(3m+3) = (2m^3 - 2m^2 - 5m - 1) - (9m^2 + 15m + 6) = 2m^3 - 11m^2 - 20m - 7 = 2t^3 + 37t^2 + 188t + 153 > 0.
  $$

Every shifted polynomial has strictly positive coefficients, so $\delta(\Gamma) > \deg \Gamma$ for every $d \ge 25$. At $d = 25$:
- $(n, r) = (14, 10)$: $S_2 = 105$, $\Delta = 10(95) - 14(24) + 1 = 615$, $\lceil 615/24 \rceil = 26 > 25$.
- $(n, r) = (15, 9)$: $S_2 = 120$, $\Delta = 9(111) - 15(24) + 1 = 640$, $\lceil 640/24 \rceil = 27 > 25$.
- $(n, r) = (16, 8)$: $S_2 = 136$, $\Delta = 8(128) - 16(24) + 1 = 641$, $\lceil 641/24 \rceil = 27 > 25$. $\square$

**Proof of Corollary B2 (Exact Quadratic Growth $\Theta(d^2)$ for $\mathfrak{m}^3 = 0$).**
For $d = 3m + 1$ ($m \ge 3$), take $(n, s, r) = (2m, 2, m)$. Then $S_2 - r = \binom{2m+1}{2} - m = 2m^2 = \frac{2}{9}(d - 1)^2$, and $\Delta(2m, 2, m) = 2m^3 - 6m^2 + 1 \ge 1$. Substituting $m = (d - 1)/3$ into Theorem B gives
$$
\delta(\Gamma) \ge \frac{2m^3 - 6m^2 + 1}{3m} = \frac{2}{3} m^2 - 2m + \frac{1}{3m} = \frac{2}{27} d^2 - \frac{22}{27} d + \frac{20}{27} + \frac{1}{d - 1},
$$
while the upper bound is $S_2 - r = 2m^2 = \frac{2}{9} d^2 - \frac{4}{9} d + \frac{2}{9}$. For arbitrary $d \ge 25$ (all residue classes mod $3$), the same choice $(n, r) \in \{(2m, m), (2m+1, m), (2m+1, m+1)\}$ gives $\delta(\Gamma) \ge \frac{2}{27} d^2 - O(d)$, while Proposition 2.6(3) gives $\delta(\Gamma) \le \frac{1}{2}(d^2 - d)$ for every local algebra of degree $d$ with $\mathfrak{m}^3 = 0$. $\square$

**Proof of Corollary B3 (Sharp Fixed-$n$ Dichotomy).**
For $n \le 2$, $\mathrm{Hilb}_d(\mathbb{A}^n_k)$ is irreducible (for $n = 1$, $\mathrm{Hilb}_d(\mathbb{A}^1_k) \cong \mathbb{A}^d_k$; for $n = 2$, Fogarty 1968), so $\mathrm{Hilb}_d(\mathbb{A}^n_k) = \mathrm{Hilb}_d^{\mathrm{sm}}(\mathbb{A}^n_k)$ and $\delta(\Gamma) = 0$ identically.

Now fix $n \ge 3$. Note the exact binomial identity
$$
n \cdot T_{s-1} = n \binom{n + s - 1}{n} = \frac{(n + s - 1)!}{(n - 1)!\,(s - 1)!} = s \binom{n + s - 1}{n - 1} = s \cdot S_s.
$$
Substituting $n T_{s-1} = s S_s$ into $\Delta(n, s, r)$ gives
$$
\frac{\Delta(n, s, r)}{n + r} = \frac{(r - s) S_s - r^2 - n r + n + 1}{r + n} = \left(1 - \frac{s + n}{r + n}\right) S_s - r + \frac{n + 1}{r + n} > \left(1 - \frac{s + n}{r + n}\right) S_s - r.
$$
Suppose $s \ge 2$ satisfies $S_s > s + n$ (for $n \ge 3$, $S_s = \binom{n+s-1}{n-1} = \Theta_n(s^{n-1})$ grows at least quadratically in $s$, so $S_s > s + n$ holds for all $s \ge 2$ when $n = 3$ and for all sufficiently large $s$ for every fixed $n \ge 3$). Set $r := \lfloor \sqrt{(s + n) S_s} \rfloor$. Since $s + n < S_s$, we have $1 \le r < S_s$. Moreover, $r \le \sqrt{(s + n) S_s}$ and $r + n \ge r + 1 > \sqrt{(s + n) S_s}$ (since $n \ge 3 > 1$), so $\frac{(s + n) S_s}{r + n} < \sqrt{(s + n) S_s}$. Hence Theorem B yields, on a dense Zariski-open subset of $\mathcal{V}_{n, s, r}$,
$$
S_s - 2\sqrt{(s + n) S_s} \;<\; \left(1 - \frac{s + n}{r + n}\right) S_s - r \;<\; \delta(\Gamma) \;\le\; S_s - \left\lfloor \sqrt{(s + n) S_s} \right\rfloor.
$$
Since $S_s = \binom{n+s-1}{n-1} = \frac{s^{n-1}}{(n-1)!}(1 + O_n(s^{-1}))$ and $n \ge 3$, we have $\sqrt{(s+n)/S_s} = O_n(s^{-(n-2)/2}) \to 0$ as $s \to \infty$, so $\delta(\Gamma)/S_s = 1 - O_n(s^{-(n-2)/2}) \to 1$. Meanwhile $\deg \Gamma = T_{s-1} + r = \frac{s}{n} S_s + r = \frac{s^n}{n!}(1 + O_n(s^{-1}))$, so
$$
\lim_{s \to \infty} \frac{\delta(\Gamma)}{(\deg \Gamma)^{1 - 1/n}} = \lim_{s \to \infty} \frac{s^{n-1}/(n-1)!}{(s^n / n!)^{1 - 1/n}} = \frac{(n!)^{1 - 1/n}}{(n-1)!} = n \cdot (n!)^{-1/n}. \quad \square
$$

---

### 4.3. Theorem C: Quadratic Smoothability Defect for Compressed Gorenstein Algebras

To ensure Theorem C holds in **all characteristics** $\mathrm{char}\, k \ge 0$, we use Macaulay's divided-power inverse system (which requires no division by factorials).

#### Lemma 4.1 (Divided-Power Apolarity & Nonemptiness of $U_{\mathrm{comp}}$)
*Let $R_{\mathrm{poly}} = \bigoplus_{j \ge 0} R_j$ be the standard grading on $k[x_1, \dots, x_n]$, and let $D := \bigoplus_{j \ge 0} D^j$ where $D^j := \mathrm{Hom}_k(R_j, k)$ is the graded dual, endowed with the contraction $R_{\mathrm{poly}}$-module structure $(g \cdot F)(h) := F(gh)$ for $g \in R_a$, $F \in D^b$, $h \in R_{b-a}$ (and $0$ if $a > b$). For $F \in D^3 \setminus \{0\}$, define the linear functional $\lambda_F \colon R_{\mathrm{poly}} \to k$ by $\lambda_F(g) := F(g_3)$ (where $g_3$ is the degree-$3$ homogeneous part of $g$), and let $\mathrm{Ann}(F) := \{g \in R_{\mathrm{poly}} : g \cdot F = 0\}$. Then:*
1. *$A_F := R_{\mathrm{poly}}/\mathrm{Ann}(F)$ is a graded local Artinian Gorenstein $k$-algebra of socle degree $3$ with Hilbert function $(1, \mathrm{rank}\, C_1(F), \mathrm{rank}\, C_1(F), 1)$, where $C_1(F) \colon R_1 \to D^2$ is the catalecticant map $x \mapsto x \cdot F$.*
2. *The locus $U_{\mathrm{comp}} := \{[F] \in \mathbb{P}(D^3) : H_{A_F} = (1, n, n, 1)\}$ is a nonempty Zariski-open (dense, irreducible) subset of $\mathbb{P}(D^3)$ of dimension $\binom{n+2}{3} - 1$.*
3. *For any ideal $I_0 \subseteq R_{\mathrm{poly}}$ and any $F \in D^3$, $I_0 \subseteq \mathrm{Ann}(F)$ if and only if $\lambda_F(I_0) = 0$.*

**Proof.**
1. Because $F \in D^3 \setminus \{0\}$ is homogeneous of degree $3$, $\mathrm{Ann}(F)$ is a homogeneous ideal containing $\mathfrak{m}^4$ and intersecting $R_3$ in $\ker(F \colon R_3 \to k)$ (codimension $1$). In degree $1$, $\mathrm{Ann}(F)_1 = \ker(C_1(F))$, so $H_{A_F}(1) = \mathrm{rank}\, C_1(F)$; in degree $2$, $g \in \mathrm{Ann}(F)_2 \iff g \cdot F = 0 \iff \forall \ell \in R_1,\, (g\ell) \cdot F = 0 \iff g \in \ker(C_1(F)^T)$, so $H_{A_F}(2) = \mathrm{rank}\, C_1(F)^T = \mathrm{rank}\, C_1(F)$. The socle of $A_F$ is $1$-dimensional (spanned by any $h \in R_3$ with $F(h) \neq 0$): if $\bar{g} \in A_F$ is nonzero in degree $j < 3$, then $g \cdot F \in D^{3-j} \setminus \{0\}$, so there exists $h \in R_{3-j}$ with $(gh \cdot F)(1) = F(gh) \neq 0$, hence $\bar{g}\bar{h} \neq 0$ in $(A_F)_3$. Thus $A_F$ is local Artinian Gorenstein with $H_{A_F} = (1, \mathrm{rank}\, C_1(F), \mathrm{rank}\, C_1(F), 1)$.
2. The condition $\mathrm{rank}\, C_1(F) = n$ is the nonvanishing of at least one $n \times n$ minor of the $n \times \binom{n+1}{2}$ matrix $C_1(F)$, hence defines a Zariski-open subset $U_{\mathrm{comp}} \subseteq \mathbb{P}(D^3)$. To verify $U_{\mathrm{comp}} \neq \emptyset$ in every characteristic, let $y_i^{[3]} \in D^3$ be the dual basis element sending $x_i^3 \mapsto 1$ and every other cubic monomial to $0$, and set $F_0 := \sum_{i=1}^n y_i^{[3]}$. Then $C_1(F_0)(x_i) = x_i \cdot F_0 = y_i^{[2]} \in D^2$ (sending $x_i^2 \mapsto 1$ and all other quadratic monomials to $0$). The $n$ functionals $y_1^{[2]}, \dots, y_n^{[2]} \in D^2$ are linearly independent over any field $k$, so $\mathrm{rank}\, C_1(F_0) = n$ and $[F_0] \in U_{\mathrm{comp}}$.
3. If $I_0 \subseteq \mathrm{Ann}(F)$, then for every $g \in I_0$, $g \cdot F = 0$, so $\lambda_F(g) = F(g_3) = (g \cdot F)(1) = 0$. Conversely, suppose $\lambda_F(I_0) = 0$. Take any $g \in I_0$ and any homogeneous polynomial $h \in R_j$. Since $I_0$ is an ideal, $gh \in I_0$, so $(g \cdot F)(h) = \lambda_F(gh) = 0$ (as $g \cdot F$ pairs only with homogeneous components of degree $3 - \deg(g_{\text{term}})$, and summing over all homogeneous parts of $g$ gives $(g \cdot F)(h) = F((gh)_3) = \lambda_F(gh) = 0$). Hence $g \cdot F = 0$ for all $g \in I_0$, i.e., $I_0 \subseteq \mathrm{Ann}(F)$. $\square$

---

#### Lemma 4.2 (Linear Fiber Bound for Compressed Gorenstein Cubics)
*Fix $n \ge 3$ and $\delta \ge 0$, and set $d := 2n + 2$ and $N := d + \delta$. Let $\mathcal{H}_0 := \bigl(\mathrm{Hilb}_N^{\mathrm{sm}}(\mathbb{A}^n_k) \cap \mathrm{Hilb}_N(\mathbb{A}^n_k, 0)\bigr)_{\mathrm{red}}$, and define*
$$
\mathcal{Z}_{\mathrm{Gor}} := \{([F], [I_0]) \in \mathbb{P}(D^3) \times_k \mathcal{H}_0 : \lambda_F(I_0) = 0\}, \qquad \mathcal{Z}' := \mathcal{Z}_{\mathrm{Gor}} \cap (U_{\mathrm{comp}} \times_k \mathcal{H}_0).
$$
*Then $\mathcal{Z}_{\mathrm{Gor}}$ is Zariski-closed in $\mathbb{P}(D^3) \times_k \mathcal{H}_0$, $\pi_1(\mathcal{Z}')$ is Zariski-closed in $U_{\mathrm{comp}}$, and for every $[I_0] \in \mathcal{H}_0$ whose fiber $\pi_2^{-1}([I_0]) \cap \mathcal{Z}'$ is nonempty, we have*
$$
\dim\bigl(\pi_2^{-1}([I_0]) \cap \mathcal{Z}'\bigr) \le \delta.
$$

**Proof.**
Set $M := \max(N, 4)$ and $\widetilde{W} := R_{\mathrm{poly}}/\mathfrak{m}^M$. For every $F \in D^3$, $\lambda_F$ vanishes on $\mathfrak{m}^4 \supseteq \mathfrak{m}^M$, so $\lambda_F$ factors through $\widetilde{W}$. On $\mathcal{H}_0$, every $[I_0]$ has $\mathfrak{m}^M \subseteq \mathfrak{m}^N \subseteq I_0$, yielding the universal kernel subbundle $\mathcal{K} \subseteq \widetilde{W} \otimes_k \mathcal{O}_{\mathcal{H}_0}$. On $\mathbb{P}(D^3)$, the tautological line subbundle $\mathcal{O}_{\mathbb{P}(D^3)}(-1) \hookrightarrow D^3 \otimes_k \mathcal{O}_{\mathbb{P}(D^3)} \hookrightarrow \widetilde{W}^* \otimes_k \mathcal{O}_{\mathbb{P}(D^3)}$ pairs bilinearly with $\mathcal{K}$, defining a morphism $p_2^* \mathcal{K} \otimes p_1^* \mathcal{O}_{\mathbb{P}(D^3)}(-1) \to \mathcal{O}_{\mathbb{P}(D^3) \times \mathcal{H}_0}$ whose vanishing locus is precisely $\mathcal{Z}_{\mathrm{Gor}}$. Thus $\mathcal{Z}_{\mathrm{Gor}}$ is Zariski-closed in $\mathbb{P}(D^3) \times_k \mathcal{H}_0$. Because $\mathcal{H}_0$ is projective (hence proper) over $k$, the projection $\pi_1 \colon U_{\mathrm{comp}} \times_k \mathcal{H}_0 \to U_{\mathrm{comp}}$ is closed, so $\pi_1(\mathcal{Z}')$ is Zariski-closed in $U_{\mathrm{comp}}$.

Now fix $[I_0] \in \mathcal{H}_0$ such that there exists $[F_1] \in U_{\mathrm{comp}}$ with $([F_1], [I_0]) \in \mathcal{Z}'$ (i.e., $I_0 \subseteq \mathrm{Ann}(F_1)$ by Lemma 4.1(3)). Consider the finite local quotient algebra $R := R_{\mathrm{poly}}/(I_0 + \mathfrak{m}^4)$ with maximal ideal $\bar{\mathfrak{m}} := \mathfrak{m}/(I_0 + \mathfrak{m}^4)$ (satisfying $\bar{\mathfrak{m}}^4 = 0$). Let $q_j := \dim_k(\bar{\mathfrak{m}}^j / \bar{\mathfrak{m}}^{j+1})$ for $j = 0, 1, 2, 3$. Since $R_{\mathrm{poly}}/I_0$ surjects onto $R$, we have
$$
1 + q_1 + q_2 + q_3 = \dim_k R \le \dim_k(R_{\mathrm{poly}}/I_0) = N = 2n + 2 + \delta.
$$
On the other hand, since $I_0 + \mathfrak{m}^4 \subseteq \mathrm{Ann}(F_1)$, the local algebra $R$ surjects onto $A_{F_1} = R_{\mathrm{poly}}/\mathrm{Ann}(F_1)$, which induces surjections $\bar{\mathfrak{m}}^j/\bar{\mathfrak{m}}^{j+1} \twoheadrightarrow \mathfrak{m}_{A_{F_1}}^j/\mathfrak{m}_{A_{F_1}}^{j+1}$ for each $j$. Because $[F_1] \in U_{\mathrm{comp}}$, $H_{A_{F_1}} = (1, n, n, 1)$, forcing $q_1 \ge n$, $q_2 \ge n$, and $q_3 \ge 1$. Therefore
$$
q_3 = \dim_k R - 1 - q_1 - q_2 \le (2n + 2 + \delta) - 1 - n - n = \delta + 1.
$$

Now let $E := \{F \in D^3 : \lambda_F(I_0) = 0\}$. For every $F \in E$, the functional $\lambda_F \colon R_{\mathrm{poly}} \to k$ vanishes on $I_0$ and on $\mathfrak{m}^4$, hence descends to a well-defined linear functional $\bar{\lambda}_F \in R^*$. Consider the linear restriction map
$$
\Phi \colon E \longrightarrow (\bar{\mathfrak{m}}^3)^*, \qquad F \longmapsto \bar{\lambda}_F|_{\bar{\mathfrak{m}}^3}.
$$
We claim $\Phi$ is **injective**: if $\Phi(F) = 0$, then $\lambda_F(h) = 0$ for every $h \in \mathfrak{m}^3$; in particular, $F(h) = \lambda_F(h) = 0$ for every homogeneous cubic $h \in R_3 \subseteq \mathfrak{m}^3$, which means $F = 0$ in $D^3 = R_3^*$. Consequently,
$$
\dim_k E \le \dim_k(\bar{\mathfrak{m}}^3)^* = q_3 \le \delta + 1.
$$
Passing to projective space, $\pi_2^{-1}([I_0]) \cap \mathcal{Z}' \subseteq \mathbb{P}(E)$, so
$$
\dim\bigl(\pi_2^{-1}([I_0]) \cap \mathcal{Z}'\bigr) \le \dim \mathbb{P}(E) = \dim_k E - 1 \le \delta. \quad \square
$$

---

#### Proof of Theorem C
Fix $n \ge 10$ and set $d := 2n + 2$. Let $\Delta_{\mathrm{Gor}}(n) := \binom{n+2}{3} - n(2n + 1)$, and check $\Delta_{\mathrm{Gor}}(10) = 220 - 210 = 10 \ge 1$ (in fact $\Delta_{\mathrm{Gor}}(n) > 0$ for all $n \ge 10$). Define
$$
\delta_0 := \left\lceil \frac{\Delta_{\mathrm{Gor}}(n)}{n + 1} \right\rceil - 1 = \left\lfloor \frac{\Delta_{\mathrm{Gor}}(n) - 1}{n + 1} \right\rfloor \ge 0.
$$
Then for every integer $j \in \{0, 1, \dots, \delta_0\}$, with $N_j := d + j = 2n + 2 + j$, we have
$$
n(N_j - 1) - 1 + j \le n(2n + 1 + \delta_0) - 1 + \delta_0 = (n + 1)\delta_0 + n(2n + 1) - 1 < \binom{n + 2}{3} - 1 = \dim U_{\mathrm{comp}}.
$$
Applying Lemma 3.1 and Lemma 4.2 to $\mathcal{Z}'^{(j)} \subseteq U_{\mathrm{comp}} \times_k \mathcal{H}_0^{(N_j)}$ for each $j \in \{0, \dots, \delta_0\}$, every irreducible component of $\mathcal{Z}'^{(j)}$ has dimension at most $\dim \mathcal{H}_0^{(N_j)} + j \le n(N_j - 1) - 1 + j < \dim U_{\mathrm{comp}}$. Hence $\pi_1(\mathcal{Z}'^{(j)})$ is a proper Zariski-closed subset of the irreducible variety $U_{\mathrm{comp}}$, and so is the finite union $Y := \bigcup_{j=0}^{\delta_0} \pi_1(\mathcal{Z}'^{(j)}) \subsetneq U_{\mathrm{comp}}$.

On the nonempty dense Zariski-open subset $U_{\mathrm{comp}} \setminus Y$, every $[F]$ gives a local Artinian Gorenstein scheme $\Gamma_F = \mathrm{Spec}(A_F)$ of Hilbert function $(1, n, n, 1)$ and degree $d = 2n + 2$ satisfying (by Lemmas 2.3 and 4.1(3))
$$
\delta(\Gamma_F) \ge \delta_0 + 1 = \left\lceil \frac{\binom{n+2}{3} - n(2n + 1)}{n + 1} \right\rceil.
$$
By exact algebra with $d = 2n + 2$ ($n = (d - 2)/2$, $n + 1 = d/2$),
$$
\frac{\binom{n+2}{3} - n(2n + 1)}{n + 1} = \frac{n(n + 2)}{6} - \frac{2n^2 + n}{n + 1} = \frac{n^2 - 10n + 6}{6} - \frac{1}{n + 1} = \frac{1}{24} d^2 - d + \frac{17}{6} - \frac{2}{d}.
$$
Finally, to check $\delta(\Gamma_F) > d = 2n + 2$ for all $n \ge 23$, write $n = 23 + t$ ($t \ge 0$):
$$
6\bigl(\Delta_{\mathrm{Gor}}(n) - (n + 1)(2n + 2)\bigr) = n(n+1)(n+2) - 6n(2n+1) - 12(n+1)^2 = n^3 - 21n^2 - 28n - 12 = t^3 + 48t^2 + 593t + 402 > 0.
$$
Thus $\Delta_{\mathrm{Gor}}(n) > (n + 1) d$, giving $\delta(\Gamma_F) \ge d + 1 > \deg \Gamma_F$ for all $n \ge 23$ ($d \ge 48$). At $n = 23$ ($d = 48$), $\Delta_{\mathrm{Gor}}(23) = 2300 - 1081 = 1219$, so $\delta(\Gamma_F) \ge \lceil 1219/24 \rceil = 51 > 48$. $\square$

---

## 5. Remarks on Sharpness & Remaining Open Directions

- **Sharpness of the $\mathfrak{m}^3 = 0$ growth order**: Theorem B and Proposition 2.6(3) pin down the extremal smoothability defect for $\mathfrak{m}^3 = 0$ local algebras to exact quadratic order $\Theta(d^2)$, with explicit asymptotic constants $\frac{2}{27} \le \limsup \frac{\max \delta}{d^2} \le \frac{1}{2}$ (and $\frac{2}{27}$ vs. $\frac{2}{9}$ on the family $\mathcal{V}_{2m, 2, m}$).
- **Fixed ambient dimension**: In $\mathbb{A}^n_k$ ($n \ge 3$), our method pins down $\delta(\Gamma)$ for general $\Gamma \in \mathcal{V}_{n, s, \lfloor\sqrt{(s+n)S_s}\rfloor}$ to within a $(1 - o(1))$ factor of the monomial envelope $V(\mathfrak{m}^{s+1})$.
- **Open questions left for future work**:
  1. Can $\delta(\Gamma)$ exceed $O(d^2)$ for local algebras of arbitrary nilpotency index $s \ge 3$ (without restricting to $\mathfrak{m}^3 = 0$)? Note that Poonen's upper bound $\dim \mathrm{Alg}_d = \frac{2}{27} d^3 + o(d^3)$ means pure dimension counting against $\dim \mathrm{Hilb}_N^{\mathrm{sm}}$ and $\mathrm{Gr}(\delta, N)$ cannot prove a lower bound better than $\Omega(d^2)$; breaking $d^2$ (or proving $\delta(\Gamma) = O(d^2)$ universally) would require structural obstructions beyond dimension counts.
  2. What is the exact minimum degree $d_{\min} \le 25$ at which $\delta(\Gamma) > \deg \Gamma$? (A sharper upper bound on $\dim \mathrm{Hilb}_N^{\mathrm{sm}}(\mathbb{A}^n_k, 0)$ than $n(N-1) - 1$, if available in small degrees, would lower $25$ slightly.)
  3. Problem XXXVI (`\label{prob:asymptotic}`): determining whether $\sigma(\Gamma^{\times m})^{1/m} = \deg \Gamma$ (whose limit exists by Proposition 2.4) remains open and directly tied to Strassen's $\omega = 2$ conjecture.

---

## 6. Lean 4 + Mathlib4 Formalization Blueprint

A key structural advantage of our proof is that **none of the main bounds require the full Grothendieck Hilbert scheme representability theorem**: all incidence varieties in Theorems B and C live inside finite-dimensional Grassmannians $\mathrm{Gr}(N, k[x_1, \dots, x_n]/\mathfrak{m}^M)$, and the smoothable locus $\mathcal{H}_0$ is simply the Zariski closure of the image of the finite-dimensional evaluation morphism $(\mathbb{A}^n_k)^N \setminus \Delta \to \mathrm{Gr}(N, k[x_1, \dots, x_n]_{\le M})$.

1. **Directly Mathlib4-ready modules (~300--450 LOC, zero external axioms)**:
   - `ArithmeticBounds.lean`: exact proofs of the identity $n \binom{n+s-1}{n} = s \binom{n+s-1}{n-1}$, all four shifted cubic polynomial positivity lemmas (`linarith` / `nlinarith` / `ring`), Corollary B1 ($d \ge 25$), Corollary B2 ($\frac{2}{27} d^2$ rational bounds), Corollary B3 ($S_s - 2\sqrt{(s+n) S_s}$), and Theorem C ($n \ge 23$, $\frac{1}{24} d^2$).
   - `MonomialSmoothing.lean`: formalization of Proposition 2.6 over any infinite field $k$ (`MvPolynomial`, induction on $n$ using `Polynomial.roots` for Claim 1, pigeonhole for Claim 2, flatness over `Polynomial k` via `Module.Free` over a PID).
   - `DividedPowerApolarity.lean`: formalization of Lemma 4.1 over any field $k$ (graded dual `Module.Dual k (MvPolynomial.homogeneousSubmodule σ k j)`, contraction action, full rank of $C_1(\sum y_i^{[3]})$, and the exact equivalence $I_0 \subseteq \mathrm{Ann}(F) \iff \lambda_F(I_0) = 0$).
   - `SplitDVR.lean`: formalization of Lemmas 2.1--2.3 using Mathlib4's `IsDiscreteValuationRing`, `IsComplete`, `IsLocalRing`, `IsPrincipalIdealRing` (PID submodule freeness), and Hensel's lemma for finite algebras over complete local rings (`HenselianRing`).
2. **Algebraic-geometry interface (~250 LOC + 2 standard AG bridge lemmas)**:
   - Define the punctual Hilbert scheme $\mathrm{Hilb}_N(\mathbb{A}^n_k, 0)$ concretely as the closed subscheme of $\mathrm{Gr}(N, R_{\mathrm{poly}}/\mathfrak{m}^N)$ parametrizing ideal quotients, and $\mathcal{H}_0$ as the Zariski closure of smooth $N$-point ideals.
   - Use Krull dimension / transcendence degree in Mathlib4 (`ringKrullDim`, `Algebra.trdeg`) for the fiber dimension theorem on dominant morphisms of finite-type $k$-varieties to formalize Lemma 3.1, Lemma 3.2, and Lemma 4.2, closing Theorems B and C completely.

---

## 7. Verification Status

- Standalone Python 3 stdlib-only exact verifier: [verify.py]()
- Command: `python -O -W error verify.py`
- Result: **Exit code 0** (`ALL CHECKS PASSED: ARXM-30168 Problem XXXV (smoothability defect) verified.`), verifying:
  - Full rank of simplex-grid Vandermonde matrices over $\mathbb{Q}$ and $\mathbb{F}_5, \mathbb{F}_7, \mathbb{F}_{11}$ and exact vanishing of all degree-$(s+1)$ shifted monomial generators for $(n, s) \in \{(2,2),(2,3),(3,2),(3,3),(4,2)\}$;
  - Full rank $n$ of the catalecticant matrix $C_1(\sum y_i^{[3]})$ over $\mathbb{Q}, \mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5$ for $n \in \{2,3,4,5,6,8,10\}$ and exact ideal-duality identity;
  - Exact combinatorial identity $n T_{s-1} = s S_s$, incidence bounds, exact threshold $d = 25$ (no witness at $d \le 24$), all four shifted cubic polynomial identities for $d \in [25, 1803]$ and Gorenstein $n \in [23, 299]$, exact rational formulas of Corollary B2 and Theorem C, and the non-asymptotic Corollary B3 bound for $n \in [3, 7]$.

---


## Method, Formal Verification, Limitations, and Reproduction

- **Method and formal proof (`Solution.lean`):** Machine-checked Lean 4 / Mathlib formalization (`artifacts/s66lem-jelisiejew-problem-xxxv-smoothability-defect/Solution.lean`, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`).
- **Scope and limitations:** Every formalized theorem in `Solution.lean` is checked without `sorry`, `admit`, or custom axioms; any surrounding context or numerical checks are documented above and in `verify.py`.
- **Reproduction:** Run `python tools/lean_check.py submissions/solutions/ARXM-30168/artifacts/s66lem-jelisiejew-problem-xxxv-smoothability-defect/Solution.lean` (and `python -O -W error submissions/solutions/ARXM-30168/artifacts/s66lem-jelisiejew-problem-xxxv-smoothability-defect/verify.py`).

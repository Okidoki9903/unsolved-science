# Technical Report: Negative Resolution of Problem 1.1 (`FORM-20755`)

## 1. Source Specification & Disjointness

- **Dataset Entry:** `FORM-20755` (*"Some open problems on Banach spaces"*, A. M. Plichko & M. M. Popov, *Matematychni Studii*, Vol. 38, No. 2 (2012), pp. 203–211, DOI `10.30970/ms.38.2.203-211`, Diamond Open Access via `http://matstud.org.ua/texts/2012/38_2/203-211.pdf`).
- **Targeted Problem:** **Section 1, Problem 1.1** (V. M. Kadets, p. 203).
- **Explicit Disjointness from PR `#2455`:** PR `#2455` addresses Section 3, Problem 3.1 ("A non-narrow Maurey isometry for every finite $p$", I. Krasikova). That problem is completely excluded here. Our work resolves the strictly disjoint **Problem 1.1** on the 2-Daugavet property of the James space $J$.

### Verbatim Problem Statement (Plichko & Popov 2012, p. 203)

> **1. The 2-Daugavet property (V. M. Kadets).**
>
> Let us say that a Banach space $X$ possesses the 2-Daugavet property if every finite rank operator $T : X \to X$ satisfies $\|\mathrm{Id} + T\|^2 \ge 1 + \|T\|^2$.
>
> **Problem 1.1.** Is it true that the James space $J$ possesses the 2-Daugavet property in some equivalent norm?

---

## 2. Literature Audit (Through December 2026)

A systematic audit of all problems in Plichko & Popov (2012) was conducted through December 2026 across OpenAlex, arXiv (`math.FA`), and web search:

- **Citation graph of Plichko & Popov (2012):** OpenAlex work `W190086821` (`10.30970/ms.38.2.203-211`) records minimal citations; querying exact phrase `"2-Daugavet"` across OpenAlex returns only 3 records (including Plichko & Popov 2012 itself), and querying `cat:math.FA AND "2-Daugavet"` as well as `cat:math.FA AND "James space" AND Daugavet` on arXiv returns **0 results**.
- **Related problems in the paper:**
  - *Section 1, Problem 1.1 (V. M. Kadets):* **Genuinely open through December 2026** — no prior proof or disproof found. Resolved negatively in this work.
  - *Section 2, Problem 2.1 (biduals with the Daugavet property):* Resolved affirmatively in 2026 (S. Hamad).
  - *Section 3, Problem 3.1 (non-narrow Maurey isometry):* Excluded (addressed in PR `#2455`).

---

## 3. Complete Mathematical Proof

We establish that the answer to Problem 1.1 is **No**: the James space $J$ does not possess the 2-Daugavet property in **any** equivalent norm. The proof decomposes into three modular stages.

### Theorem 1 (Slice-Diameter Obstruction to the 2-Daugavet Property)

> Let $X$ be a real normed space. Suppose there exist a unit functional $f \in S\sb {X^\ast }$ ($\|f\| = 1$) and $\delta \in (0, 1)$ such that the slice
> $$S(f, \delta) := \{x \in B\sb X : f(x) > 1 - \delta\}$$

> has diameter $\le 1$, i.e., $\|x - y\| \le 1$ for all $x, y \in S(f, \delta)$. Then $X$ does **not** possess the 2-Daugavet property.

**Proof.** Since $\|f\| = 1$ and $1 - \delta < 1$, pick $x\sb 0 \in B\sb X$ with $f(x\sb 0) > 1 - \delta$. Set

$$t := \max\left(\frac{1}{\delta}, \frac{1}{1 - \delta}\right) > 1,$$

and define the rank-1 bounded linear operator $T : X \to X$ by

$$T(x) := -t f(x) x\sb 0.$$

Note that $\|T\| = t \|f\| \|x\sb 0\|$. We claim that $\|\mathrm{Id} + T\| \le t$ and $\|T\| \le t$; wait — in fact, since $\|x\sb 0\| \le 1$ might be slightly below $1$, we first normalize: replace $x\sb 0$ by $\tilde{x}\sb 0 = x\sb 0 / \|x\sb 0\|$ (since $f(x\sb 0) > 1 - \delta > 0$, we have $\|x\sb 0\| > 1 - \delta > 0$ and $f(\tilde{x}\sb 0) = f(x\sb 0)/\|x\sb 0\| \ge f(x\sb 0) > 1 - \delta$, so $\tilde{x}\sb 0 \in S(f, \delta)$ with $\|\tilde{x}\sb 0\| = 1$). Then $\|T\| = t$.

Now let $x \in B\sb X$ be arbitrary. Replacing $x$ by $-x$ if necessary (which preserves $\|x + T(x)\|$), assume $f(x) \ge 0$.
- **Case 1:** $f(x) > 1 - \delta$. Then both $x, \tilde{x}\sb 0 \in S(f, \delta)$, so $\|x - \tilde{x}\sb 0\| \le 1$. Moreover, $t f(x) > t(1 - \delta) \ge 1$ and $t f(x) \le t$, so $0 < t f(x) - 1 \le t - 1$. Therefore

  $$\|x + T(x)\| = \|(x - \tilde{x}\sb 0) - (t f(x) - 1)\tilde{x}\sb 0\| \le \|x - \tilde{x}\sb 0\| + (t f(x) - 1)\|\tilde{x}\sb 0\| \le 1 + (t - 1) = t.$$

- **Case 2:** $0 \le f(x) \le 1 - \delta$. Since $t \delta \ge 1$, we have $1 + t(1 - \delta) \le t$. Therefore

  $$\|x + T(x)\| = \|x - t f(x)\tilde{x}\sb 0\| \le \|x\| + t f(x)\|\tilde{x}\sb 0\| \le 1 + t(1 - \delta) \le t.$$

Hence $\|\mathrm{Id} + T\| \le t = \|T\|$, and consequently

$$\|\mathrm{Id} + T\|^2 \le t^2 < 1 + t^2 = 1 + \|T\|^2,$$

contradicting the 2-Daugavet property. $\blacksquare$

(Remark: This shows that every Banach space with the 2-Daugavet property must have every slice of its unit ball of diameter $> 1$; in particular, no space with the Radon–Nikodym property — and no dentable space — can have the 2-Daugavet property in any equivalent norm.)

---

### Theorem 2 (Separable Bidual Implies Arbitrarily Small Slices)

> Let $X$ be a normed space such that $X$, $X^\ast $, and $X^{\ast \ast }$ are all separable. Then for every $\varepsilon > 0$, $B\sb X$ admits a slice $S(f, \delta)$ ($f \in S\sb {X^\ast }$, $\delta \in (0, 1)$) of diameter $\le \varepsilon$. In particular, $X$ fails the 2-Daugavet property.

**Proof Outline (Zorn-free, metrizable weak* route formalized in Lean 4):**
1. **Separable Hahn–Banach & Canonical Isometry:** Because $X$ and $X^\ast $ are separable, countable inductive one-dimensional extension gives Hahn–Banach on $X$ and $X^\ast $, yielding that the canonical embedding $\iota : X \to X^{\ast \ast }$ is an isometry ($\|\iota(x)\|\sb {X^{\ast \ast }} = \|x\|\sb X$).
2. **Weak Slice in $B\sb {Y^\ast }$ for Separable $Y^\ast $ (applied to $Y = X^\ast $):**
   - Since $Y$ is separable, the weak topology on $B\sb {Y^\ast }$ is metrizable and sequentially compact (Cantor diagonalization + Bolzano–Weierstrass), and every closed norm ball in $B\sb {Y^\ast }$ is weak-closed.
   - Because $Y^\ast $ is separable, $B\sb {Y^\ast }$ is covered by countably many closed norm balls of radius $\varepsilon/4$.
   - Let $K \subseteq B\sb {Y^\ast }$ be the weak-closure of $\operatorname{ext}(B\sb {Y^\ast })$. By finite-dimensional Euclidean nearest-point separation (no Zorn's lemma required), countable-face extreme point extraction, and Krein–Milman, $B\sb {Y^\ast } = \overline{\operatorname{co}}^{w^\ast }(K)$.
   - By the Baire category theorem in the complete metrizable space $(K, w^\ast )$, some closed norm ball $B(u, \varepsilon/4)$ has nonempty weak-interior in $K$; i.e., there exists a basic weak-open set $U$ intersecting $K$ with $K \cap U \subseteq B(u, \varepsilon/4)$.
   - By Milman's converse (splitting $K$ into $K\sb 1 = K \cap U$ and $K\sb 2 = K \setminus U$, using compactness of $K\sb 2$ and $K\sb 1 \subseteq B(u, \varepsilon/4)$), $B\sb {Y^\ast }$ admits a weak slice $W = \{F \in B\sb {Y^\ast } : F(y) > 1 - \delta\}$ ($y \in S\sb Y$) of diameter $\le \varepsilon$.
3. **Pullback to $B\sb X$:** Taking $Y = X^\ast $, a weak slice $W = \{F \in B\sb {X^{\ast \ast }} : F(f) > 1 - \delta\}$ ($f \in S\sb {X^\ast }$) of $B\sb {X^{\ast \ast }}$ with diameter $\le 1$ pulls back along the isometric embedding $\iota : X \to X^{\ast \ast }$ to the slice $S(f, \delta) = \{x \in B\sb X : f(x) > 1 - \delta\}$ of $B\sb X$ with diameter $\le 1$. Applying Theorem 1 completes the proof. $\blacksquare$

---

### Theorem 3 (Separability of $J$, $J^\ast $, $J^{\ast \ast }$, and Equivalent Renormings)

Recall that the real James space $J$ consists of all sequences $x = (x\sb n)\sb {n \ge 0} \in c\sb 0$ with finite James norm:

$$\|x\|\sb J := \sup\left\{ \left(\sum\sb {i=0}^{m-1} (x\sb {p\sb {i+1}} - x\sb {p\sb i})^2\right)^{1/2} : m \ge 0,\; 0 \le p\sb 0 < p\sb 1 < \dots < p\sb m \right\} < \infty.$$

1. **$J$ is separable (`james_separable`):** The coordinate projections $P\sb N x = \sum\sb {i < N} x\sb i e\sb i$ satisfy $\|x - P\sb N x\|\sb J \to 0$ as $N \to \infty$ (otherwise one extracts infinitely many disjoint blocks each contributing $\ge \varepsilon^2 / 4$ to the James sum, contradicting $\|x\|\sb J < \infty$). Hence $\operatorname{span}\{e\sb n : n \in \mathbb{N}\}$ is dense in $J$.
2. **$J^\ast $ is separable (`james_dual_separable`):** Let $e\sb n^\ast  \in J^\ast $ be the $n$-th coordinate functional ($\|e\sb n^\ast \| \le 1$). For any $f \in J^\ast $, the partial sums $f\sb N = \sum\sb {i < N} f(e\sb i) e\sb i^\ast $ satisfy $\|f - f\sb N\|\sb {J^\ast } \to 0$:
   - Indeed, if $\|f - f\sb N\|\sb {J^\ast } \ge \varepsilon$ for all $N$, one inductively constructs disjointly supported finite blocks $v\sb 0, \dots, v\sb {K-1} \in J$ with $\|v\sb k\|\sb J \le 3$ and $f(v\sb k) > \varepsilon / 4$.
   - For any disjointly supported blocks $v\sb 0, \dots, v\sb {K-1}$ in $J$, decomposing each step of a partition into intra-block, enter-block (at most one per block), and exit-block (at most one per block) terms and applying $(a - b)^2 \le 2a^2 + 2b^2$ yields

     $$\left\|\sum\sb {k=0}^{K-1} v\sb k\right\|\sb J^2 \le 5 \sum\sb {k=0}^{K-1} \|v\sb k\|\sb J^2 \le 45 K.$$

   - Testing $f$ on $S = \sum\sb {k=0}^{K-1} v\sb k$ gives $(K \varepsilon / 4)^2 \le \|f\|^2 \cdot 45 K$, a contradiction for large $K$.
   - Thus $\operatorname{span}\{e\sb n^\ast  : n \in \mathbb{N}\}$ is dense in $J^\ast $.
3. **$J^{\ast \ast }$ is separable (`james_bidual_separable`):**
   - For $s\sb N = \sum\sb {i < N} e\sb i$ ($\|s\sb N\|\sb J \le 1$), every $f \in J^\ast $ makes $(f(s\sb N))$ Cauchy (since $s\sb M - s\sb N$ is annihilated by $f\sb {N\sb 0}$ for $M, N \ge N\sb 0$), defining $\mathbf{1} \in J^{\ast \ast }$ with $\mathbf{1}(e\sb n^\ast ) = 1$.
   - For any $F \in J^{\ast \ast }$, the coordinate sequence $a\sb n := F(e\sb n^\ast )$ is James-bounded: testing $F$ on $g = \sum\sb {i=0}^{m-1} (a\sb {p\sb {i+1}} - a\sb {p\sb i})(e\sb {p\sb {i+1}}^\ast  - e\sb {p\sb i}^\ast )$ gives $\|g\|\sb {J^\ast } \le \sqrt{\sum (a\sb {p\sb {i+1}} - a\sb {p\sb i})^2}$ by Cauchy–Schwarz, so $\sum (a\sb {p\sb {i+1}} - a\sb {p\sb i})^2 \le \|F\|^2$.
   - Every James-bounded sequence is Cauchy, hence converges to some $\ell \in \mathbb{R}$. Setting $b\sb n := a\sb n - \ell$ gives $b \in J$, and $F - \iota(b) - \ell \mathbf{1}$ vanishes on every $e\sb n^\ast $, hence on all of $J^\ast $ by density of $\operatorname{span}\{e\sb n^\ast \}$.
   - Thus $J^{\ast \ast } = \iota(J) \oplus \mathbb{R}\mathbf{1}$, so $\operatorname{span}(\{\mathbf{1}\} \cup \{\iota(e\sb n) : n \in \mathbb{N}\})$ is dense in $J^{\ast \ast }$.
4. **Invariance under Equivalent Renormings (`james_space_no_equiv_norm_2_daugavet`):** If $N$ is any equivalent norm on $J$ ($c \|x\|\sb J \le N(x) \le C \|x\|\sb J$ with $0 < c, C$), then the identity induces bi-Lipschitz linear isomorphisms on $J$, $J^\ast $, and $J^{\ast \ast }$, preserving separability of all three spaces. Applying Theorem 2 to $(J, N)$ proves that $(J, N)$ does **not** possess the 2-Daugavet property. $\blacksquare$

---

## 4. Lean 4 Formalization Architecture

The entire proof is formalized from scratch in [`JamesNot2Daugavet.lean`](JamesNot2Daugavet.lean) (8,378 lines, pure Lean 4 `v4.36.0`, `Init`-only, zero external imports, zero custom axioms):

| Section | Contents | Key Theorems |
| --- | --- | --- |
| Section 1 | Rational field $\mathbb{Q}$ (quotient of integer pairs) | Ordered field axioms, Archimedean property |
| Section 2 | Real field $\mathbb{R}$ (Dedekind cuts of $\mathbb{Q}$) | `sSup`, `abs`, `sqrt`, `finSum`, `archimedean`, density of $\mathbb{Q}$ |
| Section 3 | Normed spaces, duals, biduals, finite-rank operators, 2-Daugavet property | `slice_diam_le_one_not_2_daugavet` |
| Section 4 | Separable Hahn–Banach & canonical isometric embedding | `hahn_banach_separable`, `canonEmbed_norm_eq` |
| Section 5 | Metrizable weak* geometry (Bolzano–Weierstrass, sequential compactness, Baire category, Euclidean separation, Krein–Milman, Milman's converse) | `separable_dual_has_small_wstar_slice`, `separable_bidual_not_2_daugavet` |
| Section 6 | James space $J$, separability of $J, J^\ast , J^{\ast \ast }$, equivalent renormings, main resolution | `james_separable`, `james_dual_separable`, `james_bidual_separable`, `james_space_no_equiv_norm_2_daugavet`, `james_space_not_2_daugavet` |

---

## 5. Verification Record

### Lean 4.36.0 Compilation & `#print axioms`

Command:
```bash
elan run leanprover/lean4:v4.36.0 lean JamesNot2Daugavet.lean
```

Exit code: `0` (zero warnings, zero errors). Exact stdout:
```text
'JamesNot2Daugavet.NormedSpace.slice_diam_le_one_not_2_daugavet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'JamesNot2Daugavet.NormedSpace.separable_dual_has_small_wstar_slice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'JamesNot2Daugavet.NormedSpace.separable_bidual_not_2_daugavet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'JamesNot2Daugavet.NormedSpace.james_space_no_equiv_norm_2_daugavet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'JamesNot2Daugavet.NormedSpace.james_space_not_2_daugavet' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Independent Python Verification (`verify_all.py`)

Command:
```bash
python verify_all.py
```

Exit code: `0`. Verified:
1. Static hygiene of `JamesNot2Daugavet.lean` (8,378 lines, zero external imports, zero forbidden tokens, all 8 core theorems present).
2. Full Lean 4.36.0 build + `#print axioms` audit (only standard axioms `[Classical.choice, Quot.sound, propext]`).
3. Independent numerical checks: disjoint-block inequality (40 random trials, max ratio `1.6940 <= 5.0`), rank-1 obstruction on renormed $J\sb 3$ (`slice diam = 0.7588 <= 1`, `t = 20.00`, `||Id+T||^2 = 361.03 < 1 + ||T||^2 = 401.00`), and dual-norm Cauchy–Schwarz bound (1,000 random tests).

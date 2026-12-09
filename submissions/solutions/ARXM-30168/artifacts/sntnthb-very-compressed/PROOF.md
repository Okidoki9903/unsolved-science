# Complete Disproof of Jelisiejew's Very-Compressed Component Alternatives (ARXM-30168: Problems #13 & #15, and the $r > (n^2 - 1)/3 + 1$ Regime of Problem #14)

- **Catalog ID:** `ARXM-30168`
- **Primary Source:** Joachim Jelisiejew, *Open problems in deformations of Artinian algebras, Hilbert schemes and around*, `arXiv:2307.08777v2` (revised July 2026)
- **Status:** `SOLVED_PART` — Complete characteristic-free negative resolution (disproof) of **Problem #13** (v2 L738 / Problem XV in v1) and **Problem #15** (v2 L789 / Problem XVII in v1), and complete resolution of the $r > \frac{n^2-1}{3} + 1$, $r(\binom{n}{2} - r) > n^2$ regime of **Problem #14** (`\label{prob:ShGap}`, Shafarevich's gap, v2 L752 / Problem XVI in v1).
- **Scope Exclusions Respected:** Zero overlap with Problem XXXV (`\label{prob:defect}`, smoothability defect, PRs #2631 & #3250) or Problem XIX (`\label{prob:evenDegree}`, even-degree general forms, PR #4188).

---

## 1. Exact Problem Statements (arXiv:2307.08777v2)

For fixed $n, d \ge 1$, let $s \ge 1$ be the unique integer with $\binom{n+s-1}{n} < d \le \binom{n+s}{n}$ and set $r := d - \binom{n+s-1}{n} \in \{1, \dots, \binom{n+s-1}{s}\}$. Over an arbitrary field $K$, the **very compressed locus** $\mathrm{VC}(n, d) = \mathrm{VC}(n, d)^\circ \times \mathbb{A}^n \subseteq \mathrm{Hilb}(d)(\mathbb{A}^n_K)$ parameterizes translates of local Artinian algebras $A = S / (I_s \oplus \mathfrak{m}^{s+1})$ (where $S = K[x_1, \dots, x_n]$, $\mathfrak{m} = (x_1, \dots, x_n)$, and $I_s \subseteq S_s$ has codimension $r$). Thus $\mathrm{VC}(n, d)^\circ \cong \mathrm{Gr}\bigl(r, \binom{n+s-1}{s}\bigr)$ and
$$\dim \mathrm{VC}(n, d) = n + r\left(\binom{n+s-1}{s} - r\right).$$

Jelisiejew poses the following open problems in Section 2.3 (`source/open-problems-revised.tex`, lines 738–796):

1. **Problem #13 (v2 L738 / Problem XV in v1):**
   > Is the following alternative true for all $(n, d)$: $\mathrm{VC}(n, d)$ lies in the smoothable component or it forms a component?

2. **Problem #14 (`\label{prob:ShGap}`, v2 L752 / Problem XVI in v1 — Shafarevich's gap):**
   > Let $r = d - (1 + n)$ and assume that $\frac{(n-1)(n-2)}{6} + 2 < r \le \binom{n+1}{2}$. Decide for which $(n, d)$ the locus $\mathrm{VC}(n, d)$ is a component or lies in the smoothable component.
   Right below on L763–766, Jelisiejew remarks: "The choice $r > (n^2 - 1)/3$ cannot lead to a generically reduced component [Shafarevich, p.184] (but perhaps a nonreduced component is still possible)."

3. **Problem #15 (v2 L789 / Problem XVII in v1):**
   > Is the following alternative true for most $(n, d, r)$ [meaning: "all except a short finite list of exceptions"]: $\mathrm{VC}(n, d)^r$ lies in the principal component or forms a component?

A literature audit through December 2026 (including the July 2026 revision `arXiv:2307.08777v2`, where solved problems were converted to `\begin{closedproblem}`) confirms that Problems #13, #14, and #15 remain open.

---

## 2. Main Theorem (Complete Negative Resolution in Every Ambient Dimension $n \ge 3$)

**Theorem (Characteristic-Free Disproof of Problems #13 and #15).**
Let $K$ be **any field** (of arbitrary characteristic). Let $n \ge 3$, $s \ge 2$, and $1 \le r \le N_s := \binom{n+s-1}{s}$ be integers with $d := \binom{n+s-1}{n} + r$ satisfying the two numerical inequalities:
1. *(Deformation inequality)* $n \cdot (N_s - r + 1) < N_{s+1} := \binom{n+s}{s+1}$;
2. *(Dimension-excess inequality)* $\dim \mathrm{VC}(n, d) = n + r(N_s - r) > nd = \dim \mathrm{Hilb}^{\mathrm{sm}}(d)(\mathbb{A}^n_K)$.

Then in $\mathrm{Hilb}(d)(\mathbb{A}^n_K)$:
- **(A) $\mathrm{VC}(n, d)$ does NOT lie in the smoothable component**, because $\dim \mathrm{VC}(n, d) > nd = \dim \mathrm{Hilb}^{\mathrm{sm}}(d)(\mathbb{A}^n_K)$.
- **(B) $\mathrm{VC}(n, d)$ does NOT form an irreducible component (not even a nonreduced one).**
  More strongly, **every** algebra $A = S / (I_s \oplus \mathfrak{m}^{s+1}) \in \mathrm{VC}(n, d)^\circ$ possesses an explicit flat 1-parameter deformation $\mathcal{A} = S[t] / I(t)$ over $\mathbb{A}^1_K = \mathrm{Spec} K[t]$ whose special fiber at $t = 0$ is $A$ and whose fiber at every $\lambda \in K^\times$ is a local Artinian algebra $B_\lambda = S / I(\lambda)$ of degree $d$ with Hilbert function
  $$H_{B_\lambda} = \left(1, n, \binom{n+1}{2}, \dots, \binom{n+s-2}{s-1}, r - 1, 1\right),$$
  so $\mathfrak{m}^{s+1} B_\lambda \neq 0$ and $B_\lambda \notin \mathrm{VC}(n, d)$ (even after any translation). Since $\mathrm{VC}(n, d)$ is Zariski-closed in $\mathrm{Hilb}(d)(\mathbb{A}^n_K)$, every point of $\mathrm{VC}(n, d)$ lies in $\overline{\mathrm{Hilb}(d)(\mathbb{A}^n_K) \setminus \mathrm{VC}(n, d)}$, so $\mathrm{VC}(n, d)$ has empty interior in $\mathrm{Hilb}(d)(\mathbb{A}^n_K)$ and cannot be an irreducible component.
- **(C) Infinite families in every ambient dimension $n \ge 3$ (sharp, since $\mathrm{Hilb}(d)(\mathbb{A}^n)$ is irreducible for $n \le 2$):**
  - **Shafarevich's gap ($s = 2$):** For **every $n \ge 7$**, taking $m = \lfloor \frac{(n+1)(n+2) - 1}{6} \rfloor - 1$ and $r = \binom{n+1}{2} - m$ yields a counterexample of degree $d = 1 + n + r$, starting at **$(n, d) = (7, 26)$** ($r = 18$). This resolves the $r > \frac{n^2-1}{3} + 1$, $r(\binom{n}{2} - r) > n^2$ regime of Problem #14 and refutes the possibility of even a nonreduced component there.
  - **Every ambient dimension $n \ge 3$:** For **every $n \ge 3$** and **every $s \ge 5n$**, taking $m = \lfloor \frac{N_{s+1} - 1}{n} \rfloor - 1$ and $r = N_s - m$ yields a counterexample, giving **infinitely many** counterexamples in every ambient dimension $n \ge 3$ (starting at **$(n, d) = (3, 148)$** in $\mathbb{A}^3$). Setting rank $1$ in Problem #15, where $\mathrm{VC}(n, d)^1 = \mathrm{VC}(n, d)$, simultaneously refutes the "all except a short finite list of exceptions" expectation of Problem #15.

---

## 3. Proof Outline

### 3.1 Explicit Flat 1-Parameter Deformation $I(t) \subseteq S[t]$
Fix any codimension $r$ subspace $I_s \subseteq S_s$ (dimension $m = N_s - r$).
1. Since $r \ge 1$, pick any $q_0 \in S_s \setminus I_s$.
2. Consider the subspace $U := S_1 \cdot (I_s + K q_0) \subseteq S_{s+1}$. Since $\dim_K(I_s + K q_0) = m + 1$, we have $\dim_K U \le n(m + 1) < N_{s+1} = \dim_K S_{s+1}$.
3. By linear algebra over $K$ (Gaussian elimination), there exists a nonzero linear functional $\ell \colon S_{s+1} \to K$ vanishing on $U$, and an element $c_0 \in S_{s+1}$ with $\ell(c_0) = 1$. Let $W := \ker \ell \supseteq U$, so $S_{s+1} = W \oplus K c_0$.
4. Define the $K[t]$-submodule $I(t) \subseteq S[t]$ by
   $$I(t) := I_s[t] \;\oplus\; W[t] \;\oplus\; K[t] \cdot (c_0 + t q_0) \;\oplus\; \bigoplus_{k \ge s+2} S_k[t].$$
   Equivalently, $f = \sum_{k \ge 0} f_k \in I(t)$ if and only if $f_k = 0$ for all $k < s$ and $f_s - t \cdot \ell(f_{s+1}) \cdot q_0 \in I_s[t]$.
5. **Ideal property:** For any $f \in I(t)$ and $x_i \in S_1$, the components of $x_i f$ below degree $s + 1$ vanish and the degree $s + 1$ component is $x_i f_s$. Since $f_s \in I_s[t] + K[t] q_0$, we have $\ell(x_i f_s) = 0$ (as $\ell$ vanishes on $U$), so the defining condition in degree $s$ and $s + 1$ evaluates to $0 \in I_s[t]$. Thus $I(t)$ is an ideal of $S[t]$.
6. **Freeness / Flatness of rank $d$:** Choosing a linear surjection $\pi \colon S_s \twoheadrightarrow K^r$ with $\ker \pi = I_s$ and right inverse $\sigma \colon K^r \hookrightarrow S_s$, the $K[t]$-linear map
   $$\rho \colon S[t] \longrightarrow \left(\bigoplus_{k < s} S_k[t]\right) \oplus (K^r)[t] \cong K[t]^d, \qquad \rho(f) = \bigl(f_{<s},\; \pi(f_s) - t \cdot \ell(f_{s+1}) \cdot \pi(q_0)\bigr)$$
   has right inverse $\iota(b_{<s}, b_s) = b_{<s} + \sigma(b_s)$ and $\ker \rho = I(t)$. Thus $S[t]/I(t) \cong K[t]^d$ is a **free $K[t]$-module of rank $d$** (flat over $\mathbb{A}^1_K$).
7. **Special fiber ($t = 0$):** $I(0) = I_s \oplus \mathfrak{m}^{s+1}$, giving $S/I(0) = A$.
8. **General fiber ($t = \lambda \in K^\times$):** $I(\lambda)$ contains $\mathfrak{m}^{s+2}$ (so $B_\lambda = S/I(\lambda)$ is local with maximal ideal $\mathfrak{m}$), yet $c_0 \in S_{s+1} \setminus I(\lambda)$ because $0 - \lambda \ell(c_0) q_0 = -\lambda q_0 \notin I_s$. Moreover, every element of $I(\lambda)$ has constant term $0$, whereas for any nonzero translation $p \in K^n$ ($p_i \neq 0$), $(x_i - p_i)^{s+1} \in \mathfrak{m}(p)^{s+1}$ has nonzero constant term $(-p_i)^{s+1} \neq 0$. Hence $B_\lambda \notin \mathrm{VC}(n, d)$.
9. **Zariski-closedness of $\mathrm{VC}(n, d)$:** The characteristic-polynomial morphism $\mathrm{Hilb}(d)(\mathbb{A}^n) \to (\mathbb{A}^d)^n$ maps $\mathrm{VC}(n, d) \cong \mathrm{Gr}(r, N_s) \times \mathbb{A}^n$ properly onto the closed subscheme $\Delta(\mathbb{A}^n)$ of tuples $((T - p_1)^d, \dots, (T - p_n)^d)$. By separatedness of $\mathrm{Hilb}(d)(\mathbb{A}^n)$, $\mathrm{VC}(n, d)$ is Zariski-closed in $\mathrm{Hilb}(d)(\mathbb{A}^n)$. Hence $\mathrm{VC}(n, d) \subseteq \overline{\mathrm{Hilb}(d)(\mathbb{A}^n) \setminus \mathrm{VC}(n, d)}$ cannot be an irreducible component. (In fact, varying $(I_s, K q_0, W, \lambda, p)$ gives an explicit irreducible family of dimension at least $\dim \mathrm{VC}(n, d) + (r - 1) + N_{s+1} - n(N_s - r + 1) > \dim \mathrm{VC}(n, d)$ whose closure contains $\mathrm{VC}(n, d)$.)

---

## 4. Smallest Counterexamples by Ambient Dimension

| Ambient Space | $(n, s, r)$ | Degree $d$ | $\dim \mathrm{VC}(n, d)$ | $\dim \mathrm{Hilb}^{\mathrm{sm}}(d) = nd$ | $n(\dim I_s + 1) < \dim S_{s+1}$ | General-Fiber Hilbert Function |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| $\mathbb{A}^7$ (smallest $d$) | $(7, 2, 18)$ | $26$ | $187$ | $182$ | $77 < 84$ | $(1, 7, 17, 1)$ |
| $\mathbb{A}^3$ (smallest $n$) | $(3, 8, 28)$ | $148$ | $479$ | $444$ | $54 < 55$ | $(1, 3, 6, 10, 15, 21, 28, 36, 27, 1)$ |
| $\mathbb{A}^4$ | $(4, 4, 23)$ | $58$ | $280$ | $232$ | $52 < 56$ | $(1, 4, 10, 20, 22, 1)$ |
| $\mathbb{A}^5$ | $(5, 3, 23)$ | $44$ | $281$ | $220$ | $65 < 70$ | $(1, 5, 15, 22, 1)$ |
| $\mathbb{A}^6$ | $(6, 3, 37)$ | $65$ | $709$ | $390$ | $120 < 126$ | $(1, 6, 21, 36, 1)$ |

---

## 5. Formalization & Independent Verification

### 5.1 Standalone Pure Lean 4 (`v4.36.0`) Formalization
- **File:** `VeryCompressedDeformation.lean` (2,240 lines, `Init`-only, zero external imports, zero custom axioms, zero macros, zero warnings).
- **First-Principles Constructions:**
  - Abstract field `MyField K` and finite-dimensional linear algebra (`finSum`, `dot`, `inSpan`, and Gaussian elimination `exists_nonzero_functional_vanishing_on_span`).
  - Constructive monomial type `Mono n m` with explicit inverse bijections `monoToFin` / `finToMono` to `Fin (starsBars n m)`, proved equal to `binom (n + m - 1) m`, and commuting variable multiplication `mulVar`.
  - Full 1-parameter deformation `inDefIdeal` in $S[t]$, explicit free $K[t]$-module splitting `projST` / `sectST` of rank $d = \binom{n+s-1}{n} + r$, special fiber `defIdeal_special_fiber_zero`, general fiber separation `defIdealEval_general_fiber_not_in_VC`, and both infinite-family dimension-excess theorems.
- **Verified Main Theorems & `#print axioms` Footprints:**
  - `VeryCompressedDeformation.exists_nonzero_functional_vanishing_on_span`: `[propext, Classical.choice, Quot.sound]`
  - `VeryCompressedDeformation.main_deformation_theorem`: `[propext, Classical.choice, Quot.sound]`
  - `VeryCompressedDeformation.counterexample_7_26`: `[propext, Quot.sound]`
  - `VeryCompressedDeformation.counterexample_3_148`: `[propext, Quot.sound]`
  - `VeryCompressedDeformation.infinite_family_shafarevich_gap`: `[propext, Quot.sound]`
  - `VeryCompressedDeformation.infinite_family_every_dim_ge_3`: `[propext, Classical.choice, Quot.sound]`
  - `VeryCompressedDeformation.master_disproof_very_compressed_alternative`: `[propext, Classical.choice, Quot.sound]`

### 5.2 Independent Python Verification
- **File:** `verify_all.py` (portable stdlib-only Python 3).
- Independently audits `VeryCompressedDeformation.lean`, verifies all combinatorial families ($7 \le n \le 100$ at $s = 2$; $3 \le n \le 25$, $5n \le s \le 5n+5$), and constructs explicit $26 \times 26$ commuting multiplication matrices $M_1(t), \dots, M_7(t)$ for $\mathrm{VC}(7, 26)^\circ$ (both monomial and dense random $I_2$) over $\mathbb{Q}$ (`fractions.Fraction`) and finite fields $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5, \mathbb{F}_7$, verifying exact commutativity, $\mathfrak{m}^4 = 0$, special fiber Hilbert function $(1, 7, 18)$, and general fiber Hilbert function $(1, 7, 17, 1)$.

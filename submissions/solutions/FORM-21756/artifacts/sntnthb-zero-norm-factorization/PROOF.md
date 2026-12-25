# FORM-21756: Complete Factorization Theory of Zero-Norm Left Polynomials in Split and Dual Quaternions

- **Target Paper:** Zijia Li, Daniel F. Scharler, and Hans-Peter Schröcker, *Factorization results for left polynomials in some associative real algebras: State of the art, applications, and open questions*, `arXiv:1803.06194` [math.RA], *J. Comput. Appl. Math.* **349** (2019), pp. 508–522.
- **Status:** `SOLVED_PART` — Complete resolution of **Remark 2** (`arXiv:1803.06194`: "Polynomials with the property $\nu(C) = 0$ are not covered in this text. Their factorizability requires a separate investigation.").
- **PR Disjointness:** 100% disjoint from open PR `#3766` (projection factorization / lifting in dual algebras, Section 5.5) and open PR `#3317` (lifting factorizations over Clifford algebras).

---

## 1. Literature Audit (2019–December 2026)

Extracting all open problems and gaps from the verbatim source of `arXiv:1803.06194`:

| Source Location in `arXiv:1803.06194` | Subproblem | Status through Dec 2026 |
|---|---|---|
| Section 5.2 (Thm 4) | Quadratic split quaternion polynomials ($\nu(C) \neq 0$) | **Solved** by Scharler–Siegele–Schröcker (2020, *Adv. Appl. Clifford Algebras* 30:11, `arXiv:1908.05093`). |
| Section 5.1 / Ex. 10 | Arbitrary-degree split quaternion polynomials ($\nu(C) \neq 0$) | **Solved** by Scharler–Schröcker (2021, *Adv. Appl. Clifford Algebras* 31:29, `arXiv:2010.05751`), which explicitly excludes $\nu(C) = 0$. |
| Section 5.3 (Thm 5) | Bounded non-generic motion polynomials in $\mathbb{DH}[t]$ | **Solved** by Li–Schröcker–Skopenkov–Scharler (2025, *SIAM J. Appl. Algebra Geom.* 9(1):186–210, `arXiv:2209.02306`). |
| Section 5.4 (Thm 6) | Unbounded motion polynomials in $\mathbb{DH}[t]$ | Necessary multiplicity condition established in Li–Schröcker–Skopenkov–Scharler (2025); irregular quadratics studied by Thimm–Li–Schröcker–Siegele (2025/2026, `arXiv:2504.08350`). |
| Section 5.5 (Eq. 9) | Projection factorization / non-motion polynomials in $\mathbb{DH}[t]$ | Studied by Siegele–Pfurner–Schröcker (2021) and **excluded** (PR `#3766`, PR `#3317`). |
| **Remark 2 (Sec. 3)** | Zero-norm polynomials ($\nu(C) = 0$) in $\mathbb S[t]$ and $\mathbb{DH}[t]$ | **Genuinely open** through Dec 2026; explicitly excluded by both `arXiv:1803.06194` and Scharler–Schröcker (2021). **Resolved here.** |

---

## 2. Mathematical Results

Let $K$ be a commutative field with $\mathrm{char}(K) \neq 2$, and let $\mathbb S_K \cong C\ell^+_{(1,2,0)}$ denote the split quaternion algebra over $K$ with basis $\{1, \mathbf i_s, \mathbf j_s, \mathbf k_s\}$ ($\mathbf i_s^2 = \mathbf j_s^2 = 1$, $\mathbf k_s^2 = -1$, $\mathbf i_s\mathbf j_s = -\mathbf k_s$, $\mathbf j_s\mathbf k_s = \mathbf i_s$, $\mathbf k_s\mathbf i_s = \mathbf j_s$), conjugation $x^* = a_0 - a_1\mathbf i_s - a_2\mathbf j_s - a_3\mathbf k_s$, and norm $\nu(x) = x x^* = a_0^2 - a_1^2 - a_2^2 + a_3^2$.

We say $K$ has the **Quadratic Factor Property (QFP)** if every monic polynomial in $K[t]$ of degree $\ge 3$ has a monic quadratic factor in $K[t]$ (satisfied by $\mathbb{R}$ via the Fundamental Theorem of Algebra and trivially by $\mathbb{C}$).

### 2.1 Involutive Algebra Isomorphism and Rank-1 Decomposition

- **Theorem 1 (`normPoly_eq_zero_iff`):** The explicit map

$$
\Phi(a_0 + a_1\mathbf i_s + a_2\mathbf j_s + a_3\mathbf k_s) =
\begin{pmatrix}
a_0 + a_1 & a_2 - a_3 \\
a_2 + a_3 & a_0 - a_1
\end{pmatrix}
$$

  is an involutive $K$-algebra isomorphism $\mathbb S_K \xrightarrow{\sim} M_2(K)$ intertwining conjugation with adjugate and norm with determinant. Lifted coefficientwise to $\mathbb S_K[t] \xrightarrow{\sim} M_2(K[t])$, we have $\nu(C) = 0 \iff \det(\Phi(C)) = 0$.

- **Canonical Rank-1 Decomposition (`rank1_decomp_of_det_zero`):** Every nonzero $M \in M_2(K[t])$ with $\det M = 0$ factors via Euclidean Bézout GCD as

$$
M(t) = g(t)\, u(t) v(t)^\top,
$$

  where $g \in K[t]$ is monic (the maximal scalar factor $\mathrm{mrpf}(C)$ of degree $d_g$) and $u, v \in K[t]^2$ are Bézout-primitive of degrees $d_u, d_v$ satisfying $d_g + d_u + d_v = \deg C$.

### 2.2 Constructive Companion-Matrix Row Peeling Lemma (`row_peeling_exists`)

Over any QFP field $K$, for every $n \ge 1$ and every pair $(w_1, w_2) \in K[t]^2$ with $w_1$ monic of degree $n$ and $\deg w_2 \le n - 1$, there exist $H_1, \dots, H_n \in M_2(K)$ such that the first row of $(tI - H_1)\cdots(tI - H_n)$ equals $(w_1, w_2)$.
The inductive step forms $F(t) = t w_1(t) + w_2(t)$ (monic of degree $n + 1 \ge 3$), extracts a monic quadratic factor $M(t) = t^2 + pt + q$ with $F = M u_1$, defines $u_2 = (t + p)u_1 - w_1$ (of degree $\le n - 2$), and peels off the companion matrix

$$
H_n = \begin{pmatrix} -p & -q \\ 1 & 0 \end{pmatrix}
$$

on the right. Combined with $GL_2(K)$ basis change and transpose duality, this yields general row and column factorizations (`row_factorization`, `col_factorization`).

### 2.3 Main Theorem A: Definition-2 Factorizability of Zero-Norm Split Quaternion Polynomials

- **`zero_norm_def2_factorization_iff` & `conjugate_annihilation_iff_right_ideal`:** Over any QFP field $K$ ($\mathrm{char}\, K \neq 2$), for any $C \in \mathbb S_K[t]$ of degree $n \ge 1$ with $\nu(C) = 0$ and leading coefficient $c_n \neq 0$, the following are equivalent:
  1. $C$ has a Definition-2 factorization $C = c_n (t - h_1)(t - h_2)\cdots(t - h_n)$ with $h_i \in \mathbb S_K$;
  2. **Conjugate annihilation:** $c_n^* C = 0$ in $\mathbb S_K[t]$;
  3. **Right ideal / right ruling membership:** $\forall k,\; c_k \in c_n \mathbb S_K$ (geometrically, all nonzero $[c_k]$ lie on the unique right ruling of the null quadric $\mathcal{N}$ through $[c_n]$);
  4. The left null degree vanishes ($d_u = 0$).
- **Two-Parameter Infinite Family (`zero_norm_def2_two_param_family`):** Whenever a Definition-2 factorization exists, there is an explicit injective 2-parameter family $K \times K \to (\mathbb S_K)^n$ of distinct Definition-2 factorizations obtained by perturbing $h_1$ by elements of the right annihilator of $c_n$.

### 2.4 Main Theorem B: Exact Sandwich Factorization for All Zero-Norm Split Quaternion Polynomials

- **`zero_norm_sandwich_iff`:** For any nonzero zero-norm $C \in \mathbb S_K[t]$ of degree $n = d_g + d_u + d_v$ with canonical rank-1 decomposition $\Phi(C) = g \cdot u v^\top$ and any position $k \le n$, $C$ has a position $k$ split-monic (sandwich) factorization

$$
C(t) = (t - h_1)\cdots(t - h_k) \cdot c_n \cdot (t - h_{k+1})\cdots(t - h_n)
$$

  **if and only if** $d_u \le k \le d_u + d_g$ and $g$ factors as $g = g_1 g_2$ with monic $g_1, g_2 \in K[t]$ of degrees $k - d_u$ and $d_g + d_u - k$, respectively.
- **Universal Sandwich Factorizability (`zero_norm_universal_sandwich`):** Taking $g_1 = 1, g_2 = g$ ($k = d_u$), **every** nonzero zero-norm $C \in \mathbb S_K[t]$ of degree $n \ge 1$ over a QFP field has a sandwich factorization (and hence a factorization into $n$ linear factors).
- **Ordered-Field Obstruction (`no_mid_sandwich_t2_plus_1`):** Over any ordered field $K$ ($\mathrm{char}\, K \neq 2$, e.g. $\mathbb{R}$), the polynomial $C(t) = \Phi^{-1}(\mathrm{diag}(t^2 + 1, 0))$ has $k = 0$ and $k = 2$ factorizations, yet has **no** $k = 1$ sandwich factorization $(t - h_1) c_2 (t - h_2)$.

### 2.5 Main Theorem C: Zero-Norm Dual Quaternion Polynomials

- **`dualQuat_zero_norm_iff`:** Over any ordered field $K$ (e.g. $\mathbb{R}$), a dual quaternion polynomial $C \in \mathbb{DH}_K[t]$ satisfies $\nu(C) = 0$ **if and only if** its primal part vanishes identically ($C = \varepsilon Q$ with $Q \in \mathbb H_K[t]$).
- **`dualQuat_zero_norm_4n_family`:** Whenever $Q = q_n (t - a_1)\cdots(t - a_n)$ in $\mathbb H_K[t]$, for **arbitrary** dual perturbations $b_1, \dots, b_n \in \mathbb H_K$ (a $4n$-dimensional family), $C = (\varepsilon q_n)(t - (a_1 + \varepsilon b_1))\cdots(t - (a_n + \varepsilon b_n))$ in $\mathbb{DH}_K[t]$.

### 2.6 Main Theorem D: Sharpness of the Quadratic Factor Property

- **`sharpness_qfp_cubic_obstruction`:** Over any field $K$ ($\mathrm{char}\, K \neq 2$), if $f \in K[t]$ is a monic cubic with no linear factor over $K$ (e.g., $f(t) = t^3 - 2$ over $\mathbb{Q}$), then $C(t) = \Phi^{-1}(\mathrm{diag}(f(t), 0)) \in \mathbb S_K[t]$ satisfies $\nu(C) = 0$ and $c_3^* C = 0$, yet has **no** Definition-2 factorization $c_3(t - h_1)(t - h_2)(t - h_3)$ over $\mathbb S_K$.

---

## 3. Formal Verification & Axiom Audit

- **Lean 4 file:** `Form21756ZeroNorm.lean` (3,519 lines, pure Lean 4 `v4.36.0`, `Init`-only, zero external imports, zero custom axioms, zero warnings).
- **Independent Python verifier:** `verify_all.py` (stdlib-only, 6 test suites, all passing).
- **Verified `#print axioms` output (all 12 main theorems):**

```text
'Form21756.normPoly_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Form21756.row_peeling_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'Form21756.zero_norm_def2_factorization_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Form21756.conjugate_annihilation_iff_right_ideal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Form21756.zero_norm_def2_two_param_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'Form21756.rank1_decomp_of_det_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Form21756.zero_norm_sandwich_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Form21756.zero_norm_universal_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
'Form21756.no_mid_sandwich_t2_plus_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Form21756.dualQuat_zero_norm_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Form21756.dualQuat_zero_norm_4n_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'Form21756.sharpness_qfp_cubic_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
```

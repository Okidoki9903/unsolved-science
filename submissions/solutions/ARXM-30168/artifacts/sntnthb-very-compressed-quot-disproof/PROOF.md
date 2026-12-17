# Technical Report: Negative Resolution of Jelisiejew's Problem XVII (`arXiv:2307.08777v2`)

**Status:** Disproof via an explicit two-parameter infinite family of counterexamples, formalized from first principles in standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero custom axioms).

---

## 1. Target Problem & Novelty Audit

- **Source:** Joachim Jelisiejew, *Open problems in deformations of Artinian algebras, Hilbert schemes and around*, `arXiv:2307.08777v2` (2026 revised edition), Section 2.3, **Problem XVII** (lines 789–796 of `open-problems-revised.tex`).
- **Verbatim Statement:**
  > **Problem XVII.** Is the following alternative true for most $(n, d, r)$: $`\mathrm{VC}_{n, d}^r`$ lies in the principal component or forms a component?
  >
  > Here "most" means: "all except a short finite list of exceptions". By [Jelisiejew–Šivic, 2022], the alternative holds for $d \le 7$ except for $(n, d, r) = (4, 7, 3), (4, 7, 4)$; in many cases we do get a component.
- **Exclusion Check:** Problem XVII (#17) is strictly disjoint from all previously covered problems in `ARXM-30168` (XIII, XV, XVI, XIX, XXI, XXXIV, XXXV). In particular, our $s = 1$ counterexample family has $r \ge 5$ (and fails for $r = 1$), so it is strictly a Quot-scheme phenomenon disjoint from Problem XV ($r = 1$).
- **Novelty Audit (through December 2026):**
  - In the 2026 revised version `arXiv:2307.08777v2`, Jelisiejew marked known resolved problems with `\begin{closedproblem}`; Problem XVII remains an open `\begin{problem}`.
  - Web searches across arXiv, Zenodo, and citing papers (2023–2026) for `"Problem XVII"`, `"VC_{n,d}^r"`, `"very compressed modules"`, and `"lies in the principal component or forms a component"` returned zero prior proofs or disproofs.

---

## 2. Mathematical Proof

Let $\mathbb{k}$ be an algebraically closed field of **arbitrary characteristic**, let $`S = \mathbb{k}[x_1, \dots, x_n]`$, and let $`\mathfrak{m} = (x_1, \dots, x_n) \subset S`$.

### 2.1. The $s = 1$ Very Compressed Locus

Fix integers $n, r, e \ge 1$ with $1 \le e \le rn$, and set $d = r + e$. Then $r \binom{n}{n} = r < d \le r(n + 1) = r \binom{n+1}{n}$, so the cutoff degree is $s = 1$.

A point $`[M_0] \in (\mathrm{VC}_{n, r+e}^r)^{\circ} \subseteq \mathrm{Quot}_{r+e}^r(\mathbb{A}^n, 0)`$ is a quotient $`M_0 = S^{\oplus r} / K_0`$ supported at $0$ with Hilbert function $`H_{M_0} = (r, e, 0, \dots)`$. Since $`H_{M_0}(0) = r`$ and $`H_{M_0}(i) = 0`$ for $i \ge 2$, we have $`\mathfrak{m}^2 S^{\oplus r} \subseteq K_0 \subseteq \mathfrak{m} S^{\oplus r}`$, so $`K_0 = V \oplus S_{\ge 2}^{\oplus r}`$ where $`V \subseteq S_1^{\oplus r} \cong \mathbb{k}^{rn}`$ has codimension $e$ (dimension $rn - e$). Equivalently, $`M_0`$ is specified by a surjective linear map $`B : S_1^{\oplus r} \twoheadrightarrow \mathbb{k}^e`$ (an $e \times rn$ matrix of full rank $e$, hence possessing a right inverse $R$ with $`BR = I_e`$) with $V = \ker B$.

Thus $`(\mathrm{VC}_{n, r+e}^r)^{\circ} \cong \mathrm{Gr}(e, rn)`$ is smooth and irreducible of dimension $e(rn - e)$, and

$$\mathrm{VC}_{n, r+e}^r = (\mathrm{VC}_{n, r+e}^r)^{\circ} \times \mathbb{A}^n \subseteq \mathrm{Quot}_{r+e}^r(\mathbb{A}^n)$$

is irreducible of dimension

$$\dim \mathrm{VC}_{n, r+e}^r = e(rn - e) + n.$$

### 2.2. Step 1: Obstruction to Lying in the Principal Component

The principal component $`\mathcal{P} \subseteq \mathrm{Quot}_d^r(\mathbb{A}^n)`$ is irreducible of dimension $d(n + r - 1)$ (see Jelisiejew–Šivic, §3.4). Whenever
$$e(rn - e) + n > (r + e)(n + r - 1), \tag{1}$$
we have $`\dim \mathrm{VC}_{n, r+e}^r > \dim \mathcal{P}`$, so $`\mathrm{VC}_{n, r+e}^r`$ **cannot** be contained in $\mathcal{P}$.

### 2.3. Step 2: Explicit Flat Deformation Out of $`\overline{\mathrm{VC}_{n, r+e}^r}`$

Assume now that
$$n(rn - e + 1) < r \binom{n + 1}{2} = \dim_{\mathbb{k}} S_2^{\oplus r}. \tag{2}$$

Let $`[M_0] \in (\mathrm{VC}_{n, r+e}^r)^{\circ}`$ be **arbitrary**, represented by a full-rank $e \times rn$ matrix $B$ with right inverse $R$ ($`BR = I_e`$). Split $B$ into its first $e - 1$ rows $`A \in \mathrm{Mat}_{(e-1) \times rn}(\mathbb{k})`$ and its last row $`b^T \in \mathrm{Mat}_{1 \times rn}(\mathbb{k})`$, and let $`R_A \in \mathrm{Mat}_{rn \times (e-1)}(\mathbb{k})`$ be the first $e - 1$ columns of $R$, so $`A R_A = I_{e-1}`$.

1. **Kernel dimension:** Since $`A R_A = I_{e-1}`$, the kernel $`W := \ker A \subseteq S_1^{\oplus r}`$ has dimension $rn - (e - 1) = rn - e + 1$.
2. **Nonzero functional on $`S_2^{\oplus r}`$:** The subspace $`S_1 \cdot W \subseteq S_2^{\oplus r}`$ is spanned by $n(rn - e + 1)$ vectors. By (2), $`n(rn - e + 1) < \dim_{\mathbb{k}} S_2^{\oplus r}`$, so there exists a **nonzero** linear functional $`\varphi : S_2^{\oplus r} \to \mathbb{k}`$ vanishing identically on $`S_1 \cdot W`$.
3. **Deformation matrices:** For each $k \in \{1, \dots, n\}$ and $j \in \{1, \dots, e - 1\}$, define
   $$c_{k, j} := \varphi\big(x_k \cdot R_A(\cdot, j)\big) \in \mathbb{k},$$
   and consider the affine-linear family of $(r + e) \times (r + e)$ block matrices over $\mathbb{k}[t]$:
   $$X_k(t) := \begin{pmatrix} 0_{r \times r} & 0_{r \times (e-1)} & 0_{r \times 1} \\ A_k & 0_{(e-1) \times (e-1)} & 0_{(e-1) \times 1} \\ b_k^T & -t \, c_k^T & 0_{1 \times 1} \end{pmatrix},$$
   where $`A_k \in \mathrm{Mat}_{(e-1) \times r}(\mathbb{k})`$ and $`b_k^T \in \mathrm{Mat}_{1 \times r}(\mathbb{k})`$ are the blocks of $A$ and $b^T$ corresponding to variable $`x_k`$.
4. **Key identity:** For every $l \in \{1, \dots, n\}$ and $a \in \{1, \dots, r\}$, the vector $`w_{l, a} := x_l e_a - R_A(A_l e_a) \in S_1^{\oplus r}`$ satisfies $`A(w_{l, a}) = A_l e_a - A_l e_a = 0`$, so $`w_{l, a} \in W`$. Hence $`x_k \cdot w_{l, a} \in S_1 \cdot W \subseteq \ker \varphi`$, which yields
   $$(c_k^T A_l)_a = \sum_{j=1}^{e-1} \varphi\big(x_k \cdot R_A(\cdot, j)\big) (A_l)_{j, a} = \varphi(x_k x_l e_a).$$
5. **Verification of all Quot-scheme properties:**
   - **Commutativity:** For all $t, k, l$, the product $`X_k(t) X_l(t)`$ is supported solely in row $r + e$, columns $1, \dots, r$, with entry $`-t (c_k^T A_l)_a = -t \varphi(x_k x_l e_a)`$. Since $`x_k x_l = x_l x_k`$ in $`S_2`$, we have $`X_k(t) X_l(t) = X_l(t) X_k(t)`$ for all $t, k, l$.
   - **Support stays at $0$:** $`X_k(t) X_l(t) X_m(t) = 0`$ identically for all $t, k, l, m$, so $`\mathfrak{m}^3 M_t = 0`$ and $`\mathrm{Supp}(M_t) = \{0\}`$ for all $t$.
   - **Surjectivity / Flatness:** The standard basis vectors $`e_1, \dots, e_r`$ together with $`\{X_k(t) e_a\}`$ span $\mathbb{k}^{r+e}$ for every $t$ (because the bottom $e \times r$ block of $`X_k(t)`$ is independent of $t$ and equals $`B_k`$, which has right inverse $R$). Thus $S[t]^{\oplus r} \twoheadrightarrow \mathbb{k}[t]^{r+e}$ is a flat family of length $r + e$ defining a morphism $`\psi : \mathbb{A}^1_t \to \mathrm{Quot}_{r+e}^r(\mathbb{A}^n, 0)`$.
   - **Special fiber ($t = 0$):** $`X_k(0) X_l(0) = 0`$ and the action of $`x_k`$ on $`e_1, \dots, e_r`$ is given by $`B_k`$, so $`\psi(0) = [M_0]`$.
   - **General fiber ($t \ne 0$) leaves $`\overline{\mathrm{VC}_{n, r+e}^r}`$:** Since $\varphi \ne 0$, there exist $a, k, l$ with $`\varphi(x_k x_l e_a) \ne 0`$, hence $`(X_k(t) X_l(t))_{r+e, a} = -t \varphi(x_k x_l e_a) \ne 0`$ for every $t \ne 0$. Thus $`\mathfrak{m}^2 M_t \ne 0`$ while $`\mathrm{Supp}(M_t) = \{0\}`$. Every point of $`\mathrm{VC}_{n, r+e}^r`$ lies in the closed subscheme $`\mathcal{Z}_2 = \{ [M] : \exists p \in \mathbb{A}^n,\; \mathfrak{m}_p^2 M = 0 \} \subseteq \mathrm{Quot}_{r+e}^r(\mathbb{A}^n)`$ (the image of the projective locus $`\{ \mathfrak{m}^2 M = 0 \} \subseteq \mathrm{Quot}_{r+e}^r(\mathbb{A}^n, 0)`$ translated across $\mathbb{A}^n$). Hence $`\overline{\mathrm{VC}_{n, r+e}^r} \subseteq \mathcal{Z}_2`$, whereas $`\psi(t) \notin \mathcal{Z}_2`$ for all $t \ne 0$.

By translation, **every** point of $`\mathrm{VC}_{n, r+e}^r`$ lies in the closure of $`\mathrm{Quot}_{r+e}^r(\mathbb{A}^n) \setminus \overline{\mathrm{VC}_{n, r+e}^r}`$. Therefore $`\overline{\mathrm{VC}_{n, r+e}^r}`$ contains no nonempty open subset of $`\mathrm{Quot}_{r+e}^r(\mathbb{A}^n)`$ and **cannot** be an irreducible component.

### 2.4. Infinite Counterexample Family & Small Witnesses

Setting $r = 2k$, $e = kn$, $d = r + e = k(n + 2)$ for **every** $n \ge 4$ and **every** $k \ge 5$:
- Inequality (1): $e(rn - e) + n - (r + e)(n + r - 1) = k^2(n^2 - 2n - 4) - k(n^2 + n - 2) + n > 0$.
- Inequality (2): $n(rn - e + 1) = n(kn + 1) < n(kn + k) = 2k \cdot \frac{n(n+1)}{2} = r \binom{n+1}{2}$.

Small concrete counterexamples (not in the $r = 2k, e = kn$ specialization):
- $(n, d, r) = (5, 17, 5)$ with $e = 12$: $\dim \mathrm{VC} = 161 > 153 = \dim \mathrm{Principal}$, and $n(rn - e + 1) = 70 < 75 = r \binom{n+1}{2}$.
- $(n, d, r) = (4, 19, 7)$ with $e = 12$: $\dim \mathrm{VC} = 196 > 190 = \dim \mathrm{Principal}$, and $n(rn - e + 1) = 68 < 70 = r \binom{n+1}{2}$.

---

## 3. Lean 4 Formalization & Independent Verification

### 3.1. Lean 4 Artifact (`ProblemXVII.lean`)

- **Toolchain:** `leanprover/lean4:v4.36.0` (standalone, `Init`-only, zero external imports, zero custom axioms, 1,476 lines).
- **Compilation:** `lean ProblemXVII.lean` exits with code `0`, `0` errors, `0` warnings.
- **Formalized Theorems & Axiom Audit (`#print axioms`):**
  - `ProblemXVII.exists_nonzero_orthogonal` — `[propext, Classical.choice, Quot.sound]`
  - `ProblemXVII.exists_ker_span` — `[propext, Classical.choice, Quot.sound]`
  - `ProblemXVII.vc1_flat_deformation_out` — `[propext, Classical.choice, Quot.sound]`
  - `ProblemXVII.problem_XVII_infinite_family` — `[propext, Quot.sound]`
  - `ProblemXVII.witness_5_17_5` — `[propext, Classical.choice, Quot.sound]`
  - `ProblemXVII.witness_4_19_7` — `[propext, Classical.choice, Quot.sound]`
  - `ProblemXVII.problem_XVII_disproved` — `[propext, Classical.choice, Quot.sound]`

### 3.2. Independent Python Verification (`verify_all.py`)

`verify_all.py` (portable, Python 3 stdlib-only) independently verifies:
1. Static hygiene (zero banned tokens or non-portable paths across all files).
2. Both inequalities (1) and (2) for the minimal witnesses $(5, 17, 5)$, $(4, 19, 7)$ and 650 members ($4 \le n < 30$, $5 \le k < 30$) of the infinite family.
3. Explicit matrix construction and full verification of $`X_k(t)`$ over $`\mathbb{F}_2`$ (characteristic $2$), $`\mathbb{F}_{101}`$ (odd characteristic), and $\mathbb{Q}$ (characteristic $0$, exact `fractions.Fraction`).
4. Clean Lean 4 compilation and axiom check.

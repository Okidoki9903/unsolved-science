# Technical Report: Resolution of Problem 16 in FORM-20574

**Target:** `FORM-20574` — A. Martínez-Abejón, E. Odell, and M. M. Popov, Some open problems on the classical function space $L\sb 1$, Matematychni Studii, Vol. 24, No. 2 (2005), pp. 173–191.  
**Status:** `SOLVED_PART` (Complete, loophole-free disproof of **Problem 16**, formalized in pure Lean 4 `v4.36.0` and independently verified in Python).

---

## 1. Exact Verbatim Statement of Problem 16

On page 12 of the source paper (Section 3, Operators on $L\sb 1$, immediately after the discussion of semi-embeddings and the positive face $\mathcal{P} = \{x \in S\sb {L\sb 1} : x \ge 0\}$ of the unit sphere $S\sb {L\sb 1}$, with the positive face of the unit ball $\mathcal{P}\sb B = \{x \in B\sb {L\sb 1} : x \ge 0\}$ defined on page 11):

> **Problem 16.** [14] Suppose that $T \in \mathcal{L}(L\sb 1, X)$ is such that $T\mathcal{P}$ is closed. Must $T$ be a semi-embedding?

Here reference [14] is J. Bourgain and H. P. Rosenthal, *Applications of the theory of semi-embeddings to Banach space theory*, J. Funct. Anal. **52** (1983), 149–188. A bounded linear operator $T \in \mathcal{L}(L\sb 1, X)$ is a **semi-embedding** if $T$ is injective and $T(B\sb {L\sb 1})$ is closed in $X$.

Note that in the source paper, the paragraph preceding Problem 16 implicitly assumes $T$ is injective, and there are two natural positive-face variants ($\mathcal{P} = S\sb {L\sb 1} \cap L\sb 1^+$ and $\mathcal{P}\sb B = B\sb {L\sb 1} \cap L\sb 1^+$). Our counterexample eliminates every possible ambiguity: $T$ is **injective**, maps $L\sb 1[0, 1]$ into $L\sb 1[0, 1]$ itself, and makes **$T(\mathcal{P})$, $T(\mathcal{P}\sb B)$, and $T(L\sb 1^+)$ all closed**, yet **$T(B\sb {L\sb 1})$ is not closed**.

---

## 2. Literature Audit Through December 2026

A comprehensive search of arXiv, MathSciNet/zbMATH references, and Banach space literature through December 2026 confirms:

- **Problem 16 remained genuinely open through December 2026.** While Bourgain–Rosenthal (1983) proved that $L\sb 1$ embeds into $X$ whenever there is an injective operator $T \in \mathcal{L}(L\sb 1, X)$ with $T(B\sb {L\sb 1})$ closed, and subsequent work studied semi-embeddings, $G_\delta$-embeddings, and positive-cone restrictions of operators on $L\sb 1$, no proof or counterexample to Problem 16 (whether closedness of $T(\mathcal{P})$ implies $T$ is a semi-embedding) appeared in the literature through December 2026.
- By contrast, Problem 21 of the same survey (whether every Tauberian operator $L\sb 1 \to L\sb 1$ is semi-Fredholm) was resolved negatively in 2014 (arXiv:1408.1443), and was therefore skipped.

---

## 3. Counterexample Construction and Proof

### 3.1 Definition of the Operator $T$

Decompose $[0, 1)$ into three disjoint intervals:
$$I_0 = [0, 1/2), \qquad A = [1/2, 3/4), \qquad B = [3/4, 1).$$
Identify $A$ and $B$ with $[0, 1/4)$ via $s \mapsto 1/2 + s$ and $s \mapsto 3/4 + s$, so that
$$L_1[0, 1] \cong L_1(I_0) \oplus_1 L_1(A) \oplus_1 L_1(B), \qquad \|(f, g, h)\|_1 = \|f\|_{L_1(I_0)} + \|g\|_{L_1(0, 1/4)} + \|h\|_{L_1(0, 1/4)}.$$
Partition $(0, 1/4)$ into dyadic intervals $J\sb n = [2^{-n}/4, 2^{-(n-1)}/4)$ ($n \ge 1$) and define the strictly positive bounded weight $w : (0, 1/4) \to (0, 1/2]$ by
$$w(s) = 2^{-n} \quad \text{for } s \in J_n.$$
Define $T : L\sb 1[0, 1] \to L\sb 1[0, 1]$ by
$$T(f, g, h) = \Bigl(f + 3\int_0^{1/4}(g - h)\,ds,\;\; g + h,\;\; w \cdot (g - h)\Bigr).$$

### 3.2 Boundedness and Injectivity

1. **Boundedness ($\|T\| \le 3$):**
   For any $x = (f, g, h) \in L\sb 1[0, 1]$, since $|I\sb 0| = 1/2$ and $0 < w \le 1/2$:
   $$\|T(f, g, h)\|_1 \le \|f\|_1 + \frac{3}{2}(\|g\|_1 + \|h\|_1) + (\|g\|_1 + \|h\|_1) + \frac{1}{2}(\|g\|_1 + \|h\|_1) = \|f\|_1 + 3(\|g\|_1 + \|h\|_1) \le 3\|x\|_1.$$
2. **Injectivity:**
   If $T(f, g, h) = 0$, then $w \cdot (g - h) = 0$ a.e. Since $w > 0$ a.e., $g - h = 0$ a.e. Combined with $g + h = 0$ a.e., we obtain $g = h = 0$ a.e., and then $f + 3\int(g - h) = 0$ yields $f = 0$ a.e.

### 3.3 Closedness of $T(E)$ for Every Closed $E \subseteq L\sb 1^+$

Let $E\sb N = [2^{-N}/4, 1/4)$ and $R\sb N = [0, 2^{-N}/4)$ for $N \ge 1$. On $E\sb N$, we have $w(s) \ge 2^{-N}$. For any $x = (f, g, h) \in L\sb 1[0, 1]$ with $T(x) = (u, v, z)$:
- On $E\sb N$: $|g - h| = w^{-1}|z| \le 2^N |z|$, so $|g| + |h| \le |g + h| + |g - h| \le |v| + 2^N |z|$.
- Hence
  $$\|g\|_{L_1(E_N)} + \|h\|_{L_1(E_N)} \le \|v\|_1 + 2^N \|z\|_1 \le 2^N \|Tx\|_1.$$
- For $f$: since $\|f\|\sb 1 \le \|u\|\sb 1 + \frac{3}{2}(\|g\|\sb 1 + \|h\|\sb 1)$, combining the $E\sb N$-estimate with the $R\sb N$-tail yields the **master quantitative bound** valid for every $x \in L\sb 1[0, 1]$ and every $N \ge 1$:
  $$\|x\|_1 \le 4 \cdot 2^N \|Tx\|_1 + 3\bigl(\|g\|_{L_1(R_N)} + \|h\|_{L_1(R_N)}\bigr).$$

Now suppose $(x\sb k)\sb {k \ge 0} \subset L\sb 1^+$ satisfies $T(x\sb k) \to y$ in $L\sb 1[0, 1]$. For each $k$, $x\sb k = (f\sb k, g\sb k, h\sb k)$ has $g\sb k \ge 0$ and $h\sb k \ge 0$, so
$$|g_j - g_k| + |h_j - h_k| \le (g_j + h_j) + (g_k + h_k) = v_j + v_k,$$
where $v\sb k = g\sb k + h\sb k$ is the $A$-component of $T(x\sb k)$. Therefore, for every $N \ge 1$,
$$\|g_j - g_k\|_{L_1(R_N)} + \|h_j - h_k\|_{L_1(R_N)} \le \|v_j\|_{L_1(R_N)} + \|v_k\|_{L_1(R_N)}.$$
Since $y \in L\sb 1[0, 1]$ has vanishing $L\sb 1$-tail on $R\sb N$ as $N \to \infty$ (approximated by a dyadic step function $s\sb y$), given any $\varepsilon > 0$ we choose $s\sb y$ and $N$ so that $\|y - s\sb y\|\sb 1 < \varepsilon/24$ and $\|s\sb y\|\sb {L\sb 1(R\sb N)} < \varepsilon/24$, and then choose $K$ so that $\|T(x\sb k) - y\|\sb 1 \le \varepsilon / (32 \cdot 4 \cdot 2^N)$ for all $k \ge K$. Applying the master bound to $x\sb j - x\sb k$ for $j, k \ge K$ gives
$$\|x_j - x_k\|_1 \le \frac{3}{32}\varepsilon + \frac{3}{4}\varepsilon < \varepsilon.$$
Thus $(x\sb k)$ is Cauchy in $L\sb 1[0, 1]$ and converges to some $x\sb 0 \in L\sb 1[0, 1]$. If $(x\sb k) \subset E$ with $E \subseteq L\sb 1^+$ closed, then $x\sb 0 \in E$ and $T(x\sb 0) = \lim\sb k T(x\sb k) = y \in T(E)$.

Consequently, $T(L\sb 1^+)$, $T(\mathcal{P})$, and $T(\mathcal{P}\sb B)$ are all closed in $L\sb 1[0, 1]$.

### 3.4 Failure of Semi-Embedding ($T(B\sb {L\sb 1})$ Is Not Closed)

For each $n \ge 1$, let $\phi\sb n = 4 \cdot 2^n \chi\sb {J\sb n} \in L\sb 1(0, 1/4)$, which satisfies $\int\sb 0^{1/4} \phi\sb n = 1$. Define
$$x_n = \bigl(0,\; \tfrac{1}{2}\phi_n,\; -\tfrac{1}{2}\phi_n\bigr) \in L_1[0, 1].$$
Then:
1. $\|x\sb n\|\sb 1 = \frac{1}{2}\|\phi\sb n\|\sb 1 + \frac{1}{2}\|\phi\sb n\|\sb 1 = 1$, so $x\sb n \in B\sb {L\sb 1}$.
2. $g\sb n + h\sb n = 0$, $g\sb n - h\sb n = \phi\sb n$, $\int\sb 0^{1/4}(g\sb n - h\sb n) = 1$, and $w \cdot \phi\sb n = 2^{-n}\phi\sb n$. Therefore
   $$T(x_n) = \bigl(3\chi_{[0, 1/2)},\; 0,\; 2^{-n}\phi_n\bigr).$$
3. Let $x^\ast  = (3\chi\sb {[0, 1/2)}, 0, 0) \in L\sb 1[0, 1]$. Then
   $$\|T(x_n) - x^*\|_1 = \|2^{-n}\phi_n\|_{L_1(0, 1/4)} = 2^{-n} \to 0,$$
   so $x^\ast  \in \overline{T(B\sb {L\sb 1})}$.
4. However, $T(x^\ast ) = x^\ast $ and $\|x^\ast \|\sb 1 = 3 \cdot \frac{1}{2} = \frac{3}{2} > 1$. Since $T$ is injective, $x^\ast $ is the unique preimage of $x^\ast $ under $T$, so $x^\ast  \notin T(B\sb {L\sb 1})$.

Hence $T(B\sb {L\sb 1})$ is not closed in $L\sb 1[0, 1]$, and $T$ is **not** a semi-embedding.

---

## 4. Lean 4 Formalization (`Problem16Counterexample.lean`)

The entire construction and proof are formalized from scratch in `Problem16Counterexample.lean` (4,176 lines, Lean 4 `v4.36.0`, `Init`-only, zero external imports, zero custom axioms):

- **Section 1–2:** Exact construction of $\mathbb{Q}$ (`Q`) and Cauchy-complete $\mathbb{R}$ (`Real`) as quotients.
- **Section 3:** Dyadic step functions (`DStep`) on $[0, 1)$ at level $k$ ($2^{k+2}$ uniform cells), refinement, exact $L\sb 1$-norm, and metric properties.
- **Section 4:** Complete Banach space $L\sb 1[0, 1]$ (`L1`) as the Cauchy completion of `DStep`, with proof of completeness (`L1.complete`) and closedness of `IsNonneg`, `InUnitBall`, `InUnitSphere`, `InPosFaceSphere`, and `InPosFaceBall`.
- **Section 5:** Exact dyadic truncation `T_trunc`, completion lift `T : L1 → L1`, and proof of linearity and boundedness `T_boundedLinear` ($\|Tx\|\sb 1 \le 3\|x\|\sb 1$).
- **Section 6A:** Quantitative step bound `master_step_bound` and proof of injectivity `T_injective`.
- **Section 6B:** Proof of `T_posCone_seq_cauchy` and `T_image_closed_of_subset_posCone`, yielding `T_posCone_closed`, `T_posFaceSphere_closed`, and `T_posFaceBall_closed`.
- **Section 6C:** Explicit `xStar` and `xSeq`, proofs of `xStar_norm`, `T_xStar`, `xSeq_l1norm`, `T_xSeq_tendsto_xStar`, `T_unitBall_not_closed`, and `T_not_semiEmbedding`.
- **Section 7:** Main theorem `Problem16.problem16_disproved`:

```lean
theorem problem16_disproved :
    ∃ T : L1 → L1,
      IsBoundedLinear T ∧
      Function.Injective T ∧
      L1.IsClosed (fun y => ∃ x : L1, L1.InPosFaceSphere x ∧ T x = y) ∧
      L1.IsClosed (fun y => ∃ x : L1, L1.InPosFaceBall x ∧ T x = y) ∧
      L1.IsClosed (fun y => ∃ x : L1, L1.IsNonneg x ∧ T x = y) ∧
      ¬ IsSemiEmbedding T
```

### Verification Results

- **Lean 4 (`v4.36.0`):** `elan run leanprover/lean4:v4.36.0 lean Problem16Counterexample.lean` exited with code `0`, `0` warnings, and printed:
  ```text
  'Problem16.problem16_disproved' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **Python (`verify_all.py`, 280 lines, stdlib-only):** Exited with code `0` and verified exact rational identities for `xSeq`, `xStar`, $\|T\| \le 3$, injectivity, and the positive-cone Cauchy-modulus bounds for $N = 1, \dots, 5$.

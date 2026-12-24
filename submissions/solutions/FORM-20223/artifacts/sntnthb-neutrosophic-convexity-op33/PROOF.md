# Resolution Report: FORM-20223 — Open Problem 33

## 1. Problem Statement & Source

- **Source Paper:** A. Alrida Basheer, Katy D. Ahmad, and Rozina Ali, *"On Some Open Problems About n-Cyclic Refined Neutrosophic Rings And Number Theory"*, Journal of Neutrosophic and Fuzzy Systems (JNFS), Vol. 3, No. 2, pp. 37–42 (2022), DOI `10.54216/jnfs.030204`.
- **Target Problem (Open Problem 33):** *"Define convexity in n-cyclic refined neutrosophic vector spaces."*

## 2. Independent Novelty Audit (through December 2026)

Searches were conducted across `arxiv.org`, `zenodo.org`, `americaspg.com`, `digitalrepository.unm.edu`, and general web indices for `"n-cyclic refined neutrosophic"` paired with `"convexity"` / `"convex"` / `"Open Problem 33"`, as well as existing pull requests on `Okidoki9903/unsolved-science` matching `FORM-20223`:

- Prior literature on refined neutrosophic convexity (e.g., Arshad et al. in *Neutrosophic Sets and Systems*) treats fuzzy/neutrosophic set membership grades (truth/indeterminacy/falsity functions), **not** algebraic convexity in $n$-cyclic refined neutrosophic vector spaces $V_n(I)$ over $F_n(I)$.
- No prior resolution of Open Problem 33 for general $n \ge 1$ exists in the literature or in any PR on `Okidoki9903/unsolved-science`.

## 3. Mathematical Resolution

Let $F$ be an arbitrary linearly ordered field, $V$ an arbitrary $F$-vector space, and $n \ge 1$ an integer. Indexing the $n$-cyclic indeterminacies by $\mathrm{Fin}\, n$ with $I_0 \equiv I_n$ so that $I_j I_k = I_{(j+k)\bmod n}$, we establish:

### 3.1 Canonical Decoupling Isomorphisms
The explicit maps
$$\Phi_F : F_n(I) \xrightarrow{\;\sim\;} F \times F[C_n], \qquad \Phi_V : V_n(I) \xrightarrow{\;\sim\;} V \times V[C_n]$$
given by $a_0 + \sum_{k=0}^{n-1} a_k I_k \mapsto (a_0,\, (a_0 + a_0^{(I)}) g^0 + \sum_{k=1}^{n-1} a_k g^k)$ (and analogously on $V_n(I)$) are mutually inverse ring and $F_n(I)$-module isomorphisms (`phiF_mul`, `phiV_smul`).

### 3.2 Why Naive Ordering Fails: Obstructions & Sharp Dichotomy
Defining strong convexity over $F_n(I)$ requires a ring-compatible positive cone $P \subseteq F_n(I)$ (`RingCone`), inducing the partial order $x \le_P y \iff y - x \in P$ and unit interval $[0, 1]_P = \{t \in P : 1 - t \in P\}$.

1. **No Total Ring Order (`no_total_ringCone`):** For every $n \ge 1$, the nonzero orthogonal idempotents $e_1 = 1 - I_0$ and $e_2 = I_0$ preclude any total `RingCone` on $F_n(I)$.
2. **Sharp Square-Positive Dichotomy (`sqPos_ringCone_dichotomy`):** $F_n(I)$ has a square-positive `RingCone` ($x^2 \in P$ for all $x$) **if and only if** $n \in \{1, 2\}$:
   - For $n = 1$: `sqPosCone1` on $F_1(I) \cong F \times F$ (`sqPosCone1_isSquarePos`).
   - For $n = 2$: `sqPosCone2` on $F_2(I) \cong F \times F \times F$ via the two real characters $c_0 \pm c_1$ (`sqPosCone2_isSquarePos`).
   - For every $n \ge 3$: `no_sqPos_ringCone_ge_three` proves impossibility via the unified, case-split-free sum-of-squares identity (`gr_sum_of_squares_eq_neg_ecyc`):
     $$\sum_{k=0}^{n-1} (g^k - g^{-k})^2 = -2n \, e_{\mathrm{cyc}}, \qquad e_{\mathrm{cyc}} = 1 - \frac{1}{n}\sum_{k=0}^{n-1} g^{2k}.$$
     Here $e_{\mathrm{cyc}}$ is idempotent (`grEcyc_idemp`) and satisfies $e_{\mathrm{cyc}}(0) \neq 0$ for all $n \ge 3$ (`grEcyc_zero_ne_zero`), since $|\{k \in \mathrm{Fin}\, n : 2k \equiv 0 \pmod n\}| \le 2 < n$. Hence $2n e_{\mathrm{cyc}} \in P \cap (-P) = \{0\}$, a contradiction.

### 3.3 Canonical Convexity Definitions & Complete Structure Theory
We define:
- **Weak convexity (`IsWeakConvex`):** convexity over the embedded scalar field $F \hookrightarrow F_n(I)$.
- **General $P$-convexity (`IsPConvex`):** $t u + (1 - t) v \in S$ for all $u, v \in S$ and $t \in [0, 1]_P$.
- **Canonical Cyclic Cone (`cycCone`):** $P_{\mathrm{cyc}} = \Phi_F^{-1}(F_{\ge 0} \times F_{\ge 0}[C_n])$, a valid `RingCone` for every $n \ge 1$.
  - **Unit Interval (`mem_unitInterval_cycCone`):** $t \in [0, 1]_{P_{\mathrm{cyc}}} \iff \exists t_0, t_1 \in [0, 1]_F,\, \Phi_F(t) = (t_0, t_1 \cdot \delta_0)$.
  - **Product-Factorization Theorem (`isPConvex_cycCone_iff`):** $S \subseteq V_n(I)$ is $P_{\mathrm{cyc}}$-convex iff $\Phi_V(S) = S_0 \times S_1$ with $S_0 \subseteq V$ and $S_1 \subseteq V[C_n]$ both classically $F$-convex.
- **Canonical Spectral Idempotent Cone (`specCone`):** $P_{\mathrm{spec}}$ spanned by the orthogonal idempotents $\{1 - I_0, e_{\mathrm{triv}}, e_{\mathrm{perp}}\}$ where $e_{\mathrm{triv}} = \frac{1}{n}\sum_{k=0}^{n-1} g^k$ and $e_{\mathrm{perp}} = 1 - e_{\mathrm{triv}}$.

### 3.4 Full Convexity Calculus & Strict Hierarchy Separation
- **Universal closure properties (for any `RingCone P`):** `isPConvex_imp_isWeakConvex`, `isPConvex_empty`, `isPConvex_univ`, `isPConvex_singleton`, `isPConvex_iInter`, `isPConvex_submodule`, `isPConvex_preimage_linear`, `isPConvex_image_linear`, `isPConvex_minkowskiAdd`, `isPConvex_smulSet`.
- **Convex hulls & finite combinations:** `pConvexHull_cycCone_eq_product`, `isPConvex_cycCone_finSum`.
- **Convex functions, epigraphs, sublevel sets, Jensen:** `isPConvexFn_iff_epigraph` (for any `RingCone P`), `isPConvex_sublevel` (for any `RingCone P`), `jensen_cycCone`.
- **Extreme points:** `isPExtreme_cycCone_iff` ($\mathrm{ext}_{P_{\mathrm{cyc}}}(S) = \Phi_V^{-1}(\mathrm{ext}_F(S_0) \times \mathrm{ext}_F(S_1))$).
- **Strict hierarchy separation:** `weak_strictly_weaker_than_cycCone` (all $n \ge 1$, via the diagonal) and `cycCone_strictly_weaker_than_specCone` (all $n \ge 2$, via $V \times F \cdot (v_0 \delta_0)$).
- **Master theorem:** `open_problem_33_resolution`.

## 4. Formal Verification Summary

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Lean file:** `CyclicRefinedNeutrosophicConvexity.lean` (`Init`-only, zero external imports, zero errors, zero warnings)
- **Axioms used:** Standard Lean 4 axioms only (`[Classical.choice, Quot.sound, propext]`), verified by `verify_all.py`.
- **Independent Python verification:** Exact `fractions.Fraction` verification over $\mathbb{Q}_n(I)$ for $n = 1, \dots, 8$ passes completely in `verify_all.py`.

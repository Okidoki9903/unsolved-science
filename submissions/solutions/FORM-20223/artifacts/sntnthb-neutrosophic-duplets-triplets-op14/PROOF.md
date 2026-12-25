# Complete Constructive Resolution of Open Problem 14 (`FORM-20223`)

## 1. Problem Statement & Novelty Audit
In A. Alrida Basheer, Katy D. Ahmad, and Rozina Ali, *"On Some Open Problems About n-Cyclic Refined Neutrosophic Rings And Number Theory"*, *Journal of Neutrosophic and Fuzzy Systems* (JNFS), Vol. 3, No. 2, pp. 37–42 (2022), DOI `10.54216/jnfs.030204`, **Open Problem 14** asks:

> "Find an algorithm to compute imperfect duplets and triplets in the $`n`$-cyclic refined neutrosophic rings?"

For a unital associative ring $`R`$ and integer $`n \ge 1`$, the $`n`$-cyclic refined neutrosophic ring is
```math
R_n(I) = \left\{ a_0 + \sum_{k=1}^{n} a_k I_k : a_i \in R \right\}, \qquad I_i I_j = I_{(i+j) \bmod n} \quad (I_0 \equiv I_n).
```
In any unital ring $`S`$:
- A pair $`(x, y) \in S^2`$ is an **imperfect duplet** if $`xy = yx = x`$ (and non-trivial when $`y \neq 1`$).
- A triple $`(x, y, z) \in S^3`$ is an **imperfect triplet** if $`xy = yx = x`$, $`yz = zy = z`$, and $`xz = zx = y`$ (and non-trivial when $`y \notin \{0, 1\}`$).

**Prior Literature Check (through December 2026):** Prior work studied imperfect duplets and triplets in the 2-refined (non-cyclic) ring $`R(I_1, I_2)`$ (Ahmad–Bal–Hajjari 2021; Bal–Ahmad–Hajjari–Ali 2022) and specialized low-order cases ($`n = 2`$ over $`\mathbb{Q}, \mathbb{R}`$). No prior complete structural classification or general algorithm existed for $`R_n(I)`$ across arbitrary $`n \ge 1`$, arbitrary unital rings $`R`$, $`\mathbb{Z}_n(I)`$, split fields, and modular characteristic $`p \mid n`$.

---

## 2. Summary of Main Results (All Formalized in Pure Lean 4)

### Part I — Universal Structural & Algorithmic Characterization (Arbitrary Unital Ring $`R`$, All $`n \ge 1`$)
1. **Universal Ring Isomorphism (`ncRingIso`):** For every unital associative ring $`R`$ (not necessarily commutative) and every $`n \ge 1`$, the explicit maps
   ```math
   \Phi\!\left(a_0 + \sum_{k=1}^{n} a_k I_k\right) = \left(a_0,\; (a_0 + a_n)g^0 + \sum_{k=1}^{n-1} a_k g^k\right), \qquad \Phi^{-1}\!\left(a_0, \sum_{k=0}^{n-1} c_k g^k\right) = a_0 + \sum_{k=1}^{n-1} c_k I_k + (c_0 - a_0) I_n
   ```
   form a constructive ring isomorphism $`R_n(I) \cong R \times R[C_n]`$.
2. **Product Decomposition (`ncRing_idempotent_iff`, `ncRing_duplet_iff`, `ncRing_triplet_iff`):** Imperfect duplets, imperfect triplets, and idempotents in $`R_n(I)`$ decompose independently across $`R`$ and $`R[C_n]`$.
3. **Annihilator & Circulant-Matrix Algorithm for Imperfect Duplets (`imperfectDuplet_iff_annihilator`, `ncRing_duplet_circulant_iff`):**
   - In any unital ring $`S`$, $`(x, y)`$ is an imperfect duplet iff $`x(y - 1) = (y - 1)x = 0`$.
   - Over any commutative ring $`R`$, $`(x, y) \in R_n(I)^2`$ is an imperfect duplet iff $`x_0 (y_0 - 1) = 0`$ in $`R`$ and $`(C(\hat{y}) - I_n)\hat{x} = 0`$ in $`R^n`$, where $`C(\hat{y})`$ is the $`n \times n`$ circulant matrix of $`\hat{y} \in R[C_n]`$.
4. **Automatic Idempotency, Uniqueness, and Central-Idempotent Lift for Imperfect Triplets (`imperfectTriplet_middle_idempotent`, `imperfectTriplet_unique_third`, `imperfectTriplet_central_iff_unit_lift`):**
   - Every imperfect triplet $`(x, y, z)`$ in any unital ring $`S`$ automatically satisfies $`y^2 = y`$ (idempotency of $`y`$), and $`z`$ is uniquely determined by $`(x, y)`$.
   - When $`y`$ is a central idempotent (always true for commutative $`R`$), $`(x, y)`$ extends to an imperfect triplet $`(x, y, z)`$ iff $`xy = x`$ and $`u := x + (1 - y) \in S^\times`$, with the explicit constructive formula $`z = y u^{-1}`$.

### Part II — Complete Classification in $`\mathbb{Z}_n(I)`$ for ALL $`n \ge 1`$
5. **Trace-Rank Bound for Idempotent Matrices (`trace_idempotent_bounds`):** For any field $`F`$ and any idempotent matrix $`A \in M_n(F)`$ ($`A^2 = A`$), there exists $`k \in \{0, \dots, n\}`$ such that $`\operatorname{tr}(A) = k`$, $`k = 0 \implies A = 0`$, and $`k = n \implies A = I_n`$. (Proved from first principles by induction on $`n`$ via an explicit 1-step shear similarity, with zero determinants or complex numbers.)
6. *No Non-Trivial Idempotents in $`\mathbb{Z}[C_n]`$ (`int_cyclicGroupRing_idempotent_trivial`):* Applying `trace_idempotent_bounds` to the rational circulant matrix $`C(e) \in M_n(\mathbb{Q})`$ yields $`\operatorname{tr}(C(e)) = n e_0 = k \in \{0, \dots, n\}`$, forcing $`e \in \{0, 1\}`$ for every $`n \ge 1`$.
7. **Four-Idempotent Theorem (`int_ncRing_idempotents_four`):* For every $`n \ge 1`$, $`\mathbb{Z}_n(I)`$ has *exact four** idempotents: $`0, I_n, 1 - I_n, 1`$.
8. **Complete Imperfect Triplet Classification (`int_ncRing_triplet_classification`):** Every imperfect triplet $`(x, y, z)`$ in $`\mathbb{Z}_n(I)`$ falls into one of four explicit families parameterized by $`(\varepsilon, u) \in \{\pm 1\} \times \mathbb{Z}[C_n]^\times`$:
   - $`y = 0`$: $`(0, 0, 0)`$;
   - $`y = 1 - I_n`$: $`(\varepsilon(1 - I_n), 1 - I_n, \varepsilon(1 - I_n))`$;
   - $`y = I_n`$: $`(\Phi^{-1}(0, u), I_n, \Phi^{-1}(0, u^{-1}))`$;
   - $`y = 1`$: $`(\Phi^{-1}(\varepsilon, u), 1, \Phi^{-1}(\varepsilon, u^{-1}))`$.
9. *Infinite Non-Trivial Imperfect Triplet Family in $`\mathbb{Z}_5(I)`$ (`int_ncRing5_infinitely_many_nontrivial_triplets`):* Using the fundamental unit $`v = 1 - g - g^4 \in \mathbb{Z}[C_5]^\times`$ ($`v^{-1} = 1 - g^2 - g^3`$), the powers $`(\Phi^{-1}(0, v^k), I_5, \Phi^{-1}(0, v^{-k}))`$ ($`k \in \mathbb{N}`$) yield infinitely many pairwise distinct non-trivial imperfect triplets in $`\mathbb{Z}_5(I)`$.
10. **Sharp Structural Dichotomy (`int_ncRing_nonIdempotent_duplet_exists`):** Unlike imperfect triplets (where $`y^2 = y`$ is forced), for every $`n \ge 2`$ the ring $`\mathbb{Z}_n(I)`$ contains explicit non-trivial imperfect duplets $`(x, y)`$ with $`y^2 \neq y`$, namely $`x = \sum_{k=1}^n I_k`$ and $`y = I_1`$.

### Part III — Constructive DFT Algorithm over Split Fields (All $`n \ge 1`$)
11. **Constructive DFT Isomorphism (`dftRingIso`):** Over any field $`F`$ with $`\operatorname{char}(F) \nmid n`$ and a primitive $`n`$-th root of unity $`\zeta \in F`$, `dftForward` and `dftInverse` form a constructive ring isomorphism $`F_n(I) \cong F \times F^n`$.
12. **Complete Spectral Algorithms (`ncRing_splitField_duplet_iff`, `ncRing_splitField_triplet_iff`, `mkSplitTriplet_sound`):**
    - Imperfect duplets: at each spectral coordinate $`k \in \{0, \dots, n\}`$, either $`\hat{x}_k = 0`$ or $`\hat{y}_k = 1`$. Over $`\mathbb{F}_q`$ ($`n \mid q - 1`$), the exact count is $`(2q - 1)^{n+1}`$.
    - Imperfect triplets: choose any support mask $`S \subseteq \{0, \dots, n\}`$ and unit scalars $`u_k \in F^\times`$ ($`k \in S`$), set $`(\hat{x}_k, \hat{y}_k, \hat{z}_k) = (u_k, 1, u_k^{-1})`$ for $`k \in S`$ and $`(0, 0, 0)`$ for $`k \notin S`$, and apply `dftInverse`. Over $`\mathbb{F}_q`$ ($`n \mid q - 1`$), the exact count is $`q^{n+1}`$ (with $`2^{n+1}`$ idempotents).

### Part IV — Modular Characteristic ($`p \mid n`$) & Local Ring $`F[t]/(t^e)`$
13. **Local-Ring Idempotent Triviality (`TruncPoly.truncPoly_idempotent_trivial`):* Over any field $`F`$ in *any** characteristic (including $`\operatorname{char}(F) = 2`$) and any $`e \ge 1`$, the only idempotents of $`F[t]/(t^e)`$ are $`0`$ and $`1`$. Hence for $`n = p^k`$ in characteristic $`p`$, $`F_{p^k}(I) \cong F \times F[t]/(t^{p^k})`$ has exact four idempotents $`\{0, I_n, 1 - I_n, 1\}`$.
14. **Valuation-Sum Criterion (`TruncPoly.truncPoly_mul_eq_zero_iff_valuation`):** In $`F[t]/(t^e)`$, $`(x, y)`$ is an imperfect duplet iff $`v_t(x) + v_t(y - 1) \ge e`$. Over $`\mathbb{F}_q`$, this yields exact counts: $`(2q - 1)(q^n + n(q - 1)q^{n-1})`$ imperfect duplets and $`q(1 + (q - 1)q^{n-1})`$ imperfect triplets in $`(\mathbb{F}_q)_{p^k}(I)`$.

---

## 3. Formal Verification & Audit Metrics
- **Lean 4 Version:** `leanprover/lean4:v4.36.0` (`Init`-only, zero external imports).
- **File:** `CyclicNeutrosophicDupletsTriplets.lean` (~3,300 lines, 0 errors, 0 warnings).
- **Axioms:** All 19 audited main theorems depend exclusively on standard Lean 4 axioms (`[propext, Classical.choice, Quot.sound]`), with zero custom axioms and zero banned tokens.
- **Independent Python Verification:** `python verify_all.py` passes all hygiene, Lean compilation, axiom, finite-field, DFT, and integer-ring checks (`ALL CHECKS PASSED`).

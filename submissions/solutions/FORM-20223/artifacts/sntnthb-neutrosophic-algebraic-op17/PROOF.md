# Resolution Report: Open Problem 17 of Basheer, Ahmad, and Ali (2022)

## 1. Target Problem & Literature Verification

- **Reference:** A. Alrida Basheer, Katy D. Ahmad, and Rozina Ali, *"On Some Open Problems About n-Cyclic Refined Neutrosophic Rings And Number Theory"*, *Journal of Neutrosophic and Fuzzy Systems* (JNFS) 3(2), pp. 37–42 (2022), DOI `10.54216/jnfs.030204`.
- **Open Problem 17:** "How can we find algebraic/transcendental elements in the $`n`$-cyclic refined neutrosophic ring?"
- **Exclusion & Prior-Literature Check:** Open Problem 17 is completely disjoint from PR `#3749` (which covers the universal structure theorem, Open Problem 8, and algebraic cores of Open Problems 1–7, 11, 13, 15, 16) and from Part 1 (Open Problem 19). Searches across arXiv, Zenodo, HAL, ASPG/JNFS, NSS, and ResearchGate through December 2026 confirmed no prior proof or classification for Open Problem 17.

## 2. Main Mathematical Results

Let $`\iota : K \hookrightarrow F`$ be any field extension, and let $`F_n(I)`$ be the $`n`$-cyclic refined neutrosophic ring ($`n \ge 1`$) with indeterminacies $`I_1, \dots, I_n`$ satisfying $`I_i I_j = I_{(i+j) \bmod n}`$ (with $`I_0 \equiv I_n`$).

### Theorem 1 (`open_problem_17_coprime` & `open_problem_17_transcendental_coprime`)
If $`n \cdot 1_K \neq 0`$ in $`K`$ (which holds for all characteristic-$`0`$ fields such as $`\mathbb{Q}, \mathbb{R}, \mathbb{C}`$, and all characteristic-$`p`$ fields with $`p \nmid n`$), then for every $`x = a_0 + \sum_{k=1}^n a_k I_k \in F_n(I)`$:
- $`x`$ is algebraic over $`K`$ $`\iff`$ $`a_0`$ is algebraic over $`K`$ and $`a_k`$ is algebraic over $`K`$ for all $`k \in \{1, \dots, n\}`$.
- $`x`$ is transcendental over $`K`$ $`\iff`$ $`a_0`$ is transcendental over $`K`$ or there exists $`k \in \{1, \dots, n\}`$ such that $`a_k`$ is transcendental over $`K`$.

### Theorem 2 (`open_problem_17_modular` & `open_problem_17_transcendental_modular`)
If $`\operatorname{char}(K) = p`$ is prime ($`p \cdot 1_K = 0`$) and $`n = p^e m`$ with $`m \cdot 1_K \neq 0`$, define the $`m`$ residue-class sums
$$S_r(x) := \sum_{j=0}^{p^e - 1} a_{r + j m} \in F \qquad (r \in \operatorname{Fin} m, \text{ with index } 0 \text{ denoting } I_n).$$
Then:
- $`x`$ is algebraic over $`K`$ $`\iff`$ $`a_0`$ is algebraic over $`K`$ and $`S_r(x)`$ is algebraic over $`K`$ for every $`r \in \operatorname{Fin} m`$.
- $`x`$ is transcendental over $`K`$ $`\iff`$ $`a_0`$ is transcendental over $`K`$ or there exists $`r \in \operatorname{Fin} m`$ such that $`S_r(x)`$ is transcendental over $`K`$.

### Theorem 3 (`open_problem_17_modular_counterexample`)
The naive coordinatewise criterion fails whenever $`p = \operatorname{char}(K) \mid n`$: for any prime $`p`$ with $`p \cdot 1_K = 0`$, any $`e \ge 1`$, $`m \ge 1`$, $`n = p^e m`$, and any transcendental element $`t \in F`$ over $`K`$, the explicit element
$$x = t I_m - t I_n \in F_n(I)$$
satisfies $`x^{p^e} = 0`$ (hence is algebraic over $`K`$, annihilated by $`T^{p^e} \in K[T]`$), even though both nonzero coefficients $`a_m = t`$ and $`a_n = -t`$ are transcendental over $`K`$.

### Theorem 4 (`open_problem_17_over_base_field`)
Over $`F`$ itself ($`\iota = \operatorname{id}_F`$), every element $`x \in F_n(I)`$ is algebraic over $`F`$, so $`F_n(I)`$ contains no transcendental elements over $`F`$.

## 3. Proof Architecture (Zero Determinants, Zero Algebraic Closures, Zero Zorn's Lemma)

The proof is completely elementary and self-contained, built in five stages inside `NeutrosophicAlgebraic.lean`:

1. **Rings, Fields, and Frobenius (`CRing`, `Field`, `RingHom`, `frobenius_pow_finSum`):** Self-contained commutative ring/field library, finite sums `finSum` with bijection reindexing and product splitting, binomial theorem, and the Frobenius endomorphism $`(\sum f_i)^{p^e} = \sum f_i^{p^e}`$ in prime characteristic.
2. **Univariate Polynomials and Irreducible Quotient Fields (`QuotField F h hirr`):** Little-endian polynomial arithmetic with canonical `trim`, Euclidean division (`polyDivMod_exists`), Bézout's identity (`poly_bezout`), and the field $`F[T]/(h)`$ for irreducible $`h \in F[T]`$ living in the exact same universe `Type v` as $`F`$.
3. **Finite-Dimensional Linear Dependence & Monic Divisors (`fin_span_dep`, `monic_dvd_alg_coeffs`):** Proves that algebraic elements form a subring (`isAlgebraic_add`, `isAlgebraic_mul`, `isAlgebraic_sub`, `isAlgebraic_finSum`) and, by strong induction on degree using `QuotField F h hirr`, that every coefficient of a monic divisor $`h \in F[T]`$ of a nonzero $`H \in K[T]`$ is algebraic over $`K`$.
4. **Zero-Determinant Trace-Algebraicity Theorem (`matTrace_isAlgebraic`):** Proves by strong induction on dimension $`m`$ that if $`M \in M_m(F)`$ satisfies $`P(M) = 0`$ for nonzero $`P \in K[T]`$, then $`\operatorname{Tr}(M)`$ is algebraic over $`K`$. This uses cyclic subspaces, basis extension (`linIndep_extend`, `basis_matrix_invertible`), block upper triangular reduction (`IsBlockUpper`, `botRight`), and `monic_dvd_alg_coeffs`—requiring neither determinants nor Cayley–Hamilton nor algebraic closures.
5. **Cyclic & Neutrosophic Structure (`CyclicRing`, `NeutrosophicRing`, `nrPhiC`, `foldHom`, `ker_foldHom_nilpotent`):**
   - Reduces algebraicity in $`F_n(I)`$ via the universal isomorphism $`F_n(I) \cong F \times F[C_n]`$.
   - For $`m \cdot 1_K \neq 0`$, extracts each coefficient $`u_r`$ of $`u \in F[C_m]`$ via $`\operatorname{Tr}(L_{e_{-r} u}) = m u_r`$ and `matTrace_isAlgebraic`, giving `cyclic_algebraic_iff_coeffs`.
   - For $`n = p^e m`$ in characteristic $`p`$, proves that the kernel of the folding homomorphism $`\pi_m : F[C_{p^e m}] \to F[C_m]`$ satisfies $`z^{p^e} = 0`$ (`ker_foldHom_nilpotent`), reducing algebraicity in $`F[C_{p^e m}]`$ to $`F[C_m]`$ and yielding Theorems 1–4.

## 4. Formal Verification Summary

- **Lean Version:** `leanprover/lean4:v4.36.0` (`Init`-only, zero external imports).
- **File:** `NeutrosophicAlgebraic.lean` (5,356 lines, zero warnings, exit code 0).
- **Axioms Audit (`#print axioms`):** All six exported theorems (`open_problem_17_coprime`, `open_problem_17_transcendental_coprime`, `open_problem_17_modular`, `open_problem_17_transcendental_modular`, `open_problem_17_modular_counterexample`, `open_problem_17_over_base_field`) depend exclusively on the three standard Lean 4 axioms:
  `[propext, Classical.choice, Quot.sound]`.
- **Independent Python Verification:** `verify_all.py` (stdlib-only) independently checks the universal isomorphism, regular representation and shifted trace extraction, folding homomorphism and Frobenius kernel nilpotency, explicit modular counterexamples with exact nilpotency index $`p^e`$, static hygiene rules, and Lean compilation.

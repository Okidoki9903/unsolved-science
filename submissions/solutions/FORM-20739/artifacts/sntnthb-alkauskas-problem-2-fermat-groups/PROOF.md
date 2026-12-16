# Technical Report: FORM-20739 Part 3 (Alkauskas `arXiv:1609.09842`, Section 1, Problem 2)

## 1. Problem Identification & Literature Audit

- **Source:** Giedrius Alkauskas, *Algebraic functions with Fermat property, eigenvalues of transfer operator and Riemann zeros, and other open problems*, `arXiv:1609.09842` (Sept. 30, 2016), Section 1, Problem 2.
- **Strict Disjointness from Prior Work:**
  - Excluded previously covered problems from `arXiv:1609.09842`: Problem 3 (Sec. 2, partition power-product signs), Problem 7 (Sec. 4, cubic norm form), Problem 11 (Sec. 8, projective superflows), Problem 12 (Sec. 9, Stern diatomic sequence moments).
  - Selected target: **Section 1, Problem 2**, asking for the structure of the abelian groups $\mathscr{F}/(D+\mathbb{Z}[x]+P)$, $`\mathfrak{A}_U = \mathscr{F}_U/(D_U+\mathbb{Z}[x])`$, and $`\mathfrak{P}_U = \mathscr{F}_U/(D_U+\mathbb{Z}[x]+P_U)`$, and explicitly highlighting the rational group $`\mathfrak{P}_\varnothing`$.
- **Openness Check (through December 2026):** Web searches across arXiv, Zenodo, and literature citing `arXiv:1609.09842` found zero prior determination of the group structure of $\mathscr{F}/(D+\mathbb{Z}[x]+P)$ or $`\mathfrak{P}_\varnothing`$.

## 2. Summary of Main Results

All results are formalized from first principles in standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports) in `FermatPropertyGroups.lean` (8,223 lines; compiles cleanly with zero warnings in ~20s).

| Theorem | Lean Identifier | Statement |
| :--- | :--- | :--- |
| **Theorem 1** | `FermatPropertyGroups.alg_quotient_iso_directSumQ` | $`\mathscr{F} / (D + \mathbb{Z}[x] + P) \cong \bigoplus_{n \in \mathbb{N}} \mathbb{Q}`$ |
| **Theorem 2** | `FermatPropertyGroups.rat_quotient_iso_directSumQ` | $`\mathfrak{P}_\varnothing = \mathscr{F}_\varnothing / (D_\varnothing + \mathbb{Z}[x] + P_\varnothing) \cong \bigoplus_{n \in \mathbb{N}} \mathbb{Q}`$ |
| **Theorem 3** | `FermatPropertyGroups.A_empty_has_torsion_of_every_order` | For every $m \ge 1$, $`T_m(x) = \frac{x}{(1-x)^{m+1}} \in \mathscr{F}_\varnothing`$ has exact order $m$ in $`\mathfrak{A}_\varnothing`$ |
| **Differential Descent** | `FermatPropertyGroups.isRat_of_isAlg_xDeriv` | If $U \in \mathbb{Q}[[x]]$ is algebraic over $\mathbb{Q}(x)$ and $x U'(x) \in \mathbb{Q}(x)$, then $U \in \mathbb{Q}(x)$ |

### Scope and Remaining Open Parts

This work determines the first group $\mathscr{F}/(D+\mathbb{Z}[x]+P)$ and the explicitly named rational group $`\mathfrak{P}_\varnothing`$ of Problem 2, together with the exact torsion contrast in $`\mathfrak{A}_\varnothing`$. The full classification of $`\mathfrak{A}_U`$ and $`\mathfrak{P}_U`$ for arbitrary proper algebraic extensions $\mathbb{Q}(x, U)$ (where closure under arithmetic-progression extraction $`R_{p,a}`$ generally leaves $\mathbb{Q}(x, U)$ unless the field is closed under roots-of-unity substitutions) remains open.

## 3. Proof Architecture

By the structure theorem for countable torsion-free divisible abelian groups (`iso_directSumQ`), any countable abelian group $G$ that is prime-torsion-free, prime-divisible, and contains an infinite $\mathbb{Z}$-linearly independent family is isomorphic to $`\bigoplus_{n \in \mathbb{N}} \mathbb{Q}`$. The formalization establishes each ingredient from scratch:

1. **Foundations (Sections 1–5):** Rational numbers `Q` via `Quotient`, abstract `Field`, `AbGroup`, `VecSpace` with universal linear dependence `VecSpace.lin_dep`, formal power series `FPS F` with derivation `xDeriv` and Leibniz rule, polynomials `Poly F` with Euclidean division and irreducible factorization, finite field extensions `PolyQuot g` ($F[t]/(g)$), rational functions `RatFunc F`, and algebraic/rational predicates `IsAlg` and `IsRat`.
2. **Closure Properties & Differential Descent (Section 6):**
   - Arithmetic-progression extraction $`R_{p,a}(x) = \sum_{n \equiv a \pmod p} r(n) x^n`$ and contraction $`R^{(1/p)}(x) = \sum_k r(pk) x^k`$ preserve both `IsRat` and `IsAlg`. For `IsAlg`, we adjoin a primitive $p$-th root of unity via an irreducible factor $g$ of $1 + t + \dots + t^{p-1}$ in `PolyQuot g`, average $R(\zeta^j x)$, and clear $K$-denominators via $`C(x^p) = Q_p(x) \cdot p_d(x)`$ (`Poly.exists_powSubst_mul_of_ne_zero`).
   - Differential descent (`isRat_of_isAlg_xDeriv`): if $U$ is algebraic over $\mathbb{Q}(x)$ and $x U'(x) \in \mathbb{Q}(x)$, taking the minimal polynomial $P(x, Y)$ of $U$ over $\mathbb{Q}(x)$ and differentiating yields $`P_x(x, U) + P_Y(x, U) U'(x) = 0`$; since $x U'(x) \in \mathbb{Q}(x)$, minimality forces $`\deg_Y P = 1`$, hence $U \in \mathbb{Q}(x)$. This identifies $`D_\varnothing = D \cap \mathbb{Q}(x) = \{ x U'(x) : U \in \mathbb{Q}(x) \cap \mathbb{Z}[[x]] \}`$.
3. **Prime Torsion-Freeness (Section 7b):** If $p R \in D + \mathbb{Z}[x] + P$, let $S$ be the finite list of primes containing $p$ and one prime divisor of each power-substitution exponent $`M_j \ge 2`$. Sieving out all indices divisible by any $q \in S$ (`sieveList`) annihilates the $P$-term and leaves a congruence $p \widetilde{R}(n) \equiv n \widetilde{U}(n) \pmod{0}$ for large $n$. Since $\gcd(p, n) = 1$ on the support of $\widetilde{R}$, $p \mid \widetilde{U}(n)$ for all large $n$, giving $\widetilde{R} \in D + \mathbb{Z}[x]$ and $R - \widetilde{R} \in P$.
4. **Prime Divisibility (Section 7c):** For any $R \in \mathscr{F}$ and prime $p$, let $\widetilde{R}$ be obtained by removing indices divisible by $p$, and define
   $$U(x) = -\sum_{a=1}^{p-1} a^{-1} R_{p,a}(x),$$
   where $a^{-1} \in \{1, \dots, p-1\}$ satisfies $a^{-1} a \equiv 1 \pmod{p}$. Then for every $n \ge 0$, $p \mid (\widetilde{R}(n) + n U(n))$, so $S(x) = \frac{1}{p}(\widetilde{R}(x) + x U'(x)) \in \mathbb{Z}[[x]]$ satisfies the exact identity
   $$R(x) = p \cdot S(x) - x U'(x) + (R(x) - \widetilde{R}(x)),$$
   with $S \in \mathscr{F}$ (respectively $`\mathscr{F}_\varnothing`$), $x U'(x) \in D$ (respectively $`D_\varnothing`$), and $R - \widetilde{R} \in P$ (respectively $`P_\varnothing`$).
5. **Infinite Rank (Section 7d):** For $a \in \mathbb{N}$, define
   $$R_a(x) = \frac{x^2}{(1-(a+2)x)(1-x)} = \sum_{n=2}^{\infty} \bigl((a+2)^{n-1} - 1\bigr) x^n \in \mathscr{F}_\varnothing.$$
   If $`\sum_{i < K} c_i R_i \in D + \mathbb{Z}[x] + P`$ with $`c_i \in \mathbb{Z}`$, then $n \mid s(n)$ for all $`n \ge d_f`$ coprime to $`L = \prod_j M_j`$. Substituting $n = p r$ for arbitrarily large primes $p$ yields $0 \equiv s(pr) \equiv s(r) \pmod{p}$ by Fermat's Little Theorem, so $s(r) = 0$ for all $r \ge 2$ coprime to $L$. Evaluating at $r = 1 + m L$ ($m \ge 1$) and applying Bernoulli's inequality inductively forces $`c_i = 0`$ for all $i < K$.
6. **Countability & Greedy Basis Isomorphism (Section 8):** Countability of $\mathbb{Q}[x][Y]$ and finiteness of power-series roots of nonzero polynomials (`fps_poly_finite_roots`) give `Countable AlgQuot` and `Countable P_empty`. A greedy $\mathbb{Q}$-basis construction from an enumeration of $G$ using `VecSpace.lin_dep` and `leastNat` yields `Nonempty (AbGroupIso G DirectSumQ)`.
7. **Torsion Contrast in $`\mathfrak{A}_\varnothing`$ (Section 9):** For every $m \ge 1$, $`T_m(x) = \frac{x}{(1-x)^{m+1}} = \sum_{n=1}^{\infty} \binom{n+m-1}{m} x^n`$ lies in $`\mathscr{F}_\varnothing`$ (since $p \mid \binom{p+m-1}{m}$ for all primes $p > m$), satisfies $`m T_m(x) = x U_m'(x) \in D_\varnothing`$ for $`U_m(x) = (1-x)^{-m}`$, and for $n = M \cdot m!$ ($M > \deg f$) satisfies $\binom{n+m-1}{m-1} \equiv 1 \pmod{m}$, forcing $m \mid d$ whenever $`d T_m \in D_\varnothing + \mathbb{Z}[x]`$.

## 4. Verification & Axiom Audit

Running `python verify_all.py` independently verifies:
- All arithmetic and algebraic constructions (`R_a`, divisibility decomposition, `T_m` exact order $m$).
- Static audit: zero disallowed tokens, zero external imports, zero custom axioms.
- Clean Lean 4 (`v4.36.0`) compilation with zero errors and zero warnings.
- `#print axioms` on all four main theorems reports **standard axioms only**: `[Classical.choice, Quot.sound, propext]`.

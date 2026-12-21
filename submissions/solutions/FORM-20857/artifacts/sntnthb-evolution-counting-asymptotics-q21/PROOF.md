# Resolution Report: FORM-20857, Question 21 (Counting Asymptotics)

- **Target Problem**: Question 21 (`q:count`, *Counting asymptotics*) in I. Kaygorodov, C. Martín González, and A. Viruel, *"Evolution algebras: a survey of results and a list of open problems"*, `arXiv:2610.22248` (October 2026):
  > Determine the asymptotic number of isomorphism classes of all (not necessarily perfect) $`n`$-dimensional evolution $`\mathbb{F}_q`$-algebras as $`n \to \infty`$.
- **Status**: **SOLVED_COMPLETE**
- **Formalization**: Standalone pure Lean 4 (`leanprover/lean4:v4.36.0`, `Init`-only, zero external imports, zero custom axioms, 0 errors, 0 warnings).

---

## 1. Main Theorem

Let $`K`$ be a finite field of cardinality $`q \ge 2`$, and let $`E_n(K)`$ be the number of isomorphism classes of all (not necessarily perfect) $`n`$-dimensional evolution $`K`$-algebras.

**Theorem (`EvoAsymptotics.question21_asymptotic`).**
For every finite field $`K`$ of size $`q \ge 2`$ and every rational $`\varepsilon = \mathrm{epsNum} / \mathrm{epsDen} > 0`$, there exists $`N \in \mathbb{N}`$ such that for all $`n \ge N`$,
```math
(\mathrm{epsDen} - \mathrm{epsNum}) \cdot q^{n^2}
\;\le\;
\mathrm{epsDen} \cdot n!\,(q - 1)^n \cdot E_n(K)
\;\le\;
(\mathrm{epsDen} + \mathrm{epsNum}) \cdot q^{n^2}.
```
Equivalently,
```math
E_n(K) \sim \frac{q^{n^2}}{n!\,(q - 1)^n} \qquad \text{as } n \to \infty.
```

### Comparison with Perfect Evolution Algebras

For **perfect** $`n`$-dimensional evolution $`\mathbb{F}_q`$-algebras, the structure matrix lies in $`\mathrm{GL}_n(\mathbb{F}_q)`$ and the asymptotic count is
```math
N_n^{\mathrm{perf}}(q) \sim \frac{|\mathrm{GL}_n(\mathbb{F}_q)|}{n!\,(q - 1)^n} \sim \phi(1/q) \cdot \frac{q^{n^2}}{n!\,(q - 1)^n}, \qquad \phi(1/q) = \prod_{k=1}^\infty (1 - q^{-k}).
```
Our theorem resolves the general (not necessarily perfect) case by showing that the factor $`\phi(1/q)`$ disappears completely: even though singular matrices comprise a positive asymptotic fraction $`1 - \phi(1/q)`$ of $`M_n(\mathbb{F}_q)`$ (roughly $`71.1\%`$ for $`q = 2`$), almost all singular structure matrices still yield evolution algebras whose natural basis is unique up to permutation and nonzero scaling.

---

## 2. Proof Architecture

### 2.1. Lower Bound: Minimum-Weight Uniqueness Criterion

Every $`n`$-dimensional evolution $`K`$-algebra is isomorphic to $`(K^n, \star_M)`$ for a structure matrix $`M \in M_n(K)`$, with product $`(x \star_M y)_i = \sum_{j=1}^n M_{ij} x_j y_j`$. The monomial group $`G_n = S_n \ltimes (K^\times)^n`$ of order $`n!\,(q-1)^n`$ acts on $`M_n(K)`$ via
```math
((\pi, \lambda) \cdot M)_{ij} = \lambda_i^{-1} \lambda_j^2\, M_{\pi(i), \pi(j)},
```
and matrices in the same $`G_n`$-orbit define isomorphic evolution algebras (`monAct_algIso`).

**Theorem (Minimum-Weight Uniqueness Criterion, `uniqueness_of_natural_basis`).**
Let $`M \in M_n(K)`$ and $`r \in \mathbb{N}`$. Suppose:
1. $`|\ker(M)| \le q^r`$, and
2. every nonzero vector $`w \in \ker(M)`$ has Hamming weight $`|\mathrm{supp}(w)| \ge r + 2`$.

Then every algebra isomorphism $`(K^n, \star_M) \cong (K^n, \star_{M'})`$ is induced by an element of $`G_n`$ (i.e., $`M'`$ lies in the $`G_n`$-orbit of $`M`$).

*Proof sketch (cardinality argument, zero rank/basis theory).* If $`P, Q \in \mathrm{GL}_n(K)`$ with $`PQ = QP = I`$ intertwine $`\star_M`$ and $`\star_{M'}`$, then for all $`k \neq l`$ the Hadamard product $`Q_{*k} \odot Q_{*l}`$ lies in $`\ker(M)`$ (`hadamard_in_ker`). If $`Q`$ is not monomial, some row $`i_0`$ has two nonzero entries $`Q_{i_0, k}, Q_{i_0, l}`$ ($`k \neq l`$), so $`v = Q_{*k} \odot Q_{*l} \in \ker(M) \setminus \{0\}`$ has support $`S`$ of size $`s \ge r + 2`$, and $`Q_{ik} \neq 0`$ for all $`i \in S`$. The map $`\Phi : K \times \ker(M) \to K^S`$ defined by $`\Phi(c, w)_i = c\, Q_{ik} + Q_{ik}^{-1} w_i`$ is surjective (since $`x \mapsto (Q x)|_S`$ is surjective onto $`K^S`$), yielding $`q^{r+2} \le q^s \le q \cdot |\ker(M)| \le q^{r+1}`$, a contradiction. Thus every row of $`Q`$ has at most one nonzero entry, forcing $`Q`$ to be monomial. $`\square`$

Using this criterion for a fixed threshold $`r_0 = 2\,\mathrm{epsDen} + 3`$ (depending only on $`\varepsilon`$), every isomorphism class representative $`R`$ has at most $`|G_n|`$ preimages among good matrices (`lower_bound_goodMats`). The complement of good matrices is bounded by:
- **Large-kernel bound (`badRankMats_bound`)**: by row-orthogonality counting (`orthoCount_eq`, proved by induction on $`r`$ via Gaussian elimination) and double counting linearly independent $`r_0`$-tuples in $`\ker(M)`$,
  ```math
  |\{M \in M_n(K) : |\ker(M)| > q^{r_0 - 1}\}| \cdot q^{r_0^2} \le 2^{r_0} q^{n^2}.
  ```
- **Low-weight kernel bound (`badWeightMats_bound`)**: by a direct surjection from $`(\mathrm{Fin}\, r_0 \to \mathrm{Fin}\, n) \times (\mathrm{Fin}\, r_0 \to K)`$ onto vectors of Hamming weight $`\le r_0`$ and the union bound,
  ```math
  |\{M \in M_n(K) : \exists w \in \ker(M) \setminus \{0\},\; \mathrm{wt}(w) \le r_0\}| \cdot q^n \le (n q)^{r_0} q^{n^2}.
  ```

### 2.2. Upper Bound: Burnside's Lemma and Fixed-Point Tail Decay

By double counting pairs $`(g, M)`$ with $`g \cdot M = M`$ and using that distinct algebra isomorphism representatives have disjoint $`G_n`$-orbits (`burnside_upper_bound`),
```math
|G_n| \cdot E_n(K) \le \sum_{g \in G_n} |\mathrm{Fix}(g)| = q^{n^2} + \sum_{g \in G_n \setminus \{1\}} |\mathrm{Fix}(g)|.
```
For each $`g = (\pi, \lambda) \in G_n`$, let $`f = |\mathrm{Fix}(\pi)|`$, $`m = n - f`$, and $`k = |\{i \in \mathrm{Fix}(\pi) : \lambda_i \neq 1\}|`$:
1. **Fixed-point-free functional graph inequality (`fpf_func_graph_ineq`)**: for any finite set $`S`$, any fixed-point-free function $`f : S \to S`$, and any $`a : S \to \mathbb{N}`$,
   ```math
   2 \sum_{x \in S,\; f(x) \in S} a(x)\,a(f(x)) \le \left(\sum_{x \in S} a(x)\right)^2.
   ```
2. **Diagonal constraint bound (`forcedZeroFix_ge`)**: applying the functional graph inequality to $`v \mapsto v^2`$ on $`K^\times \setminus \{1\}`$ shows that the number of forced-zero entries on $`\mathrm{Fix}(\pi)^2`$ satisfies $`2 Z_F \ge f k`$.
3. **Cycle-cover bound (`fpf_orbit_reps`, `fixCount_le`)**: on the off-fixed set $`[n]^2 \setminus \mathrm{Fix}(\pi)^2`$, $`(i, j) \mapsto (\pi(i), \pi(j))`$ is fixed-point-free, so its orbit representatives have size at most $`\lfloor (n^2 - f^2)/2 \rfloor`$, yielding
   ```math
   |\mathrm{Fix}(g)| \le q^{\mathrm{allowedFix}(g) + \lfloor (n^2 - f^2) / 2 \rfloor}.
   ```
4. **Three-regime sum (`burnside_tail_bound`)**: partitioning $`G_n \setminus \{1\}`$ into $`m \le n/2`$ (bucketed by $`(m, k)`$ with $`m + k \ge 1`$, where each bucket has size $`\le (n^3 q)^{m+k}`$ and decays by $`q^{-(m+k)\lfloor n/4 \rfloor}`$) and $`m > n/2`$ (total size $`\le (nq)^n`$ decaying by $`q^{-n\lfloor n/4 \rfloor}`$) gives $`\mathrm{epsDen} \cdot \sum_{g \neq 1} |\mathrm{Fix}(g)| \le \mathrm{epsNum} \cdot q^{n^2}`$ for all sufficiently large $`n`$.

---

## 3. Independent Computational Verification

Exact exhaustive enumeration over $`\mathbb{F}_2`$ confirms the theorem and the Minimum-Weight Uniqueness Criterion in low dimensions:

| $`n`$ | $`q`$ | $`|M_n(\mathbb{F}_q)|`$ | $`S_n`$-orbits | Exact $`E_n(2)`$ | $`q^{n^2} / n!`$ | Criterion holds | Violations |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 2 | 2 | 2 | 2.00 | 1 / 2 | 0 |
| 2 | 2 | 16 | 10 | 9 | 8.00 | 6 / 16 | 0 |
| 3 | 2 | 512 | 104 | 85 | 85.33 | 210 / 512 | 0 |

Notice that at $`n = 3, q = 2`$, $`|\mathrm{GL}_3(\mathbb{F}_2)| = 168`$, so $`210 - 168 = 42`$ singular matrices already satisfy the Minimum-Weight Uniqueness Criterion and have unique natural bases, and $`E_3(2) = 85`$ is already within $`0.4\%`$ of the asymptotic main term $`512 / 6 \approx 85.33`$.

---

## 4. Formal Verification Summary

- **File**: `EvolutionAsymptotics.lean` (4,693 lines, pure Lean 4 `v4.36.0`, `Init`-only, zero external imports).
- **Axioms verified via `#print axioms`**:
  - `EvoAsymptotics.uniqueness_of_natural_basis`: `[propext, Classical.choice, Quot.sound]`
  - `EvoAsymptotics.burnside_upper_bound`: `[propext, Classical.choice, Quot.sound]`
  - `EvoAsymptotics.question21_asymptotic`: `[propext, Classical.choice, Quot.sound]`
- **Verification command**: `python verify_all.py` passes all 4 stages (`ALL CHECKS PASSED`) with 0 errors and 0 warnings.

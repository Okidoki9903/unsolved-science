# Technical Report: Resolution of Problem 11.6 of Pandey & Pandey (2026)

## 1. Problem Identification and Novelty Audit

- **Source:** R. J. Pandey and A. K. Pandey, *"Purity in Module Theory and Its Relatives: A Survey of Foundations, Recent Advances and Open Problems"*, *Scholars Journal of Physics, Mathematics and Statistics* 13(10) (2026), 331窶・49, DOI `10.36347/sjpms.2026.v13i10.002`.
- **Target:** **Problem 11.6** (*Products of Relatively Flat Modules for Non-Finitely Presented Test Modules*), verbatim statement (p. 344):
  > Let $\mathcal{S}$ be a class of right modules that are not necessarily finitely presented, for instance all simple right modules. Characterise the rings over which the left modules $C$ with $`\operatorname{Tor}_1^R(X, C) = 0`$ for all $X \in \mathcal{S}$ are closed under direct products.
- **Scope:** Complete resolution of Problem 11.6 for arbitrary associative unital rings $R$ and arbitrary classes $\mathcal{S}$ of right $R$-modules (finitely presented or not), including the specialization to cyclic and simple test modules (max-flat / $s$-flat modules), the recovery of Proposition 3.1 (Chase's theorem for finitely presented test modules), and two sharp separation theorems proving that both classical equivalences from Proposition 3.1 fail in the non-finitely presented setting.
- **Literature and Novelty Audit (through December 2026):** Systematic web searches and targeted queries on `site:arxiv.org` and `site:zenodo.org` for `"max-flat"` + `"direct products"`, `"Tor_1"` + `"closed under direct products"` + `"Mittag-Leffler"`, `"neat-flat"` + `"products"`, `"On max-flat and max-cotorsion modules"` + `"direct product"`, and `"Problem 11.6"` + `"Pandey"` found zero prior resolution of Problem 11.6. Prior literature (Chase 1960; Couchot 2006; Xiang 2010; Bﾃｼyﾃｼkaﾅ淨ｱk窶泥urﾄ殷n 2015; Alagﾃｶz窶釘ﾃｼyﾃｼkaﾅ淨ｱk 2021; Gubitosi窶撤arra 2024; Pandey窶撤andey 2026, Proposition 3.1) resolved product closure only when the test modules are finitely presented (e.g., finitely generated maximal ideals), where product closure reduces to $`\mathrm{FP}_2`$ and to $R^I$ being relatively flat.

## 2. Mathematical Resolution

Let $R$ be an associative unital ring and $\mathcal{S}$ any class of right $R$-modules (not necessarily finitely presented or finitely generated). Set

$$
\mathcal{F}_{\mathcal{S}} := \left\{ C \in R\text{-Mod} : \forall X \in \mathcal{S},\ \operatorname{Tor}_1^R(X, C) = 0 \right\}.
$$

### 2.1 General Characterization (Theorems 1a and 1b)

For any right $R$-module $X$ and any projective presentation $`0 \to K \xrightarrow{\iota} P \xrightarrow{\pi} X \to 0`$, we prove presentation-independence of $`\operatorname{Tor}_1^R(X, C) = 0`$ (`tor1Zero_iff_of_pres`) via a direct homotopy argument. Given any set-indexed family $`\{C_i\}_{i \in I}`$ with $`\operatorname{Tor}_1^R(X, C_i) = 0`$, consider the commutative square:

$$
\begin{array}{ccc}
K \otimes_R \prod_{i \in I} C_i & \xrightarrow{\iota \otimes 1} & P \otimes_R \prod_{i \in I} C_i \\
\downarrow \phi_K & & \downarrow \phi_P \\
\prod_{i \in I} (K \otimes_R C_i) & \xrightarrow{\prod (\iota \otimes 1_{C_i})} & \prod_{i \in I} (P \otimes_R C_i)
\end{array}
$$

- The right vertical map $`\phi_P`$ is **always injective** for any projective right module $P$ (`phiMap_projective_injective`), proved by retracting $P$ onto a free right module $`F = R^{(J)}`$ and using the injective evaluation map $`F \otimes_R N \hookrightarrow N^J`$ (`evalFreeTensor_injective`, `phiMap_free_injective`).
- The bottom horizontal map is injective because each $`\iota \otimes 1_{C_i}`$ is injective.
- Consequently, $`\ker(\iota \otimes 1) = \ker(\phi_K)`$, so $`\operatorname{Tor}_1^R(X, \prod_i C_i) = 0 \iff \phi_K`$ is injective (`tor1Zero_prod_iff_phiMap_inj`).

Next, for any right $R$-module $K$ and finite tuple $`\bar{k} = (k_1, \dots, k_n) \in K^n`$, a **relation witness** $(p, m, A, B)$ consists of matrices $`A \in M_{n \times m}(R)`$, $`B \in M_{p \times m}(R)`$ such that there exist $`y_1, \dots, y_p \in K`$ with

$$
\sum_{j=1}^n k_j A_{j,r} + \sum_{s=1}^p y_s B_{s,r} = 0 \quad (\forall r = 1, \dots, m).
$$

For a left $R$-module $C$, let $`\operatorname{PP}_C(A, B)`$ be the pp-definable subgroup of $C^n$ consisting of tuples $`\bar{c}`$ for which there exists $`\bar{d} \in C^m`$ satisfying $`c_j = \sum_r A_{j,r} d_r`$ and $`\sum_r B_{s,r} d_r = 0`$. Using right exactness of tensor product on the free presentation $`R^n \oplus R^{(K)} \twoheadrightarrow K`$, we prove the **Exact Equational Criterion** (`tensor_finSum_zero_iff`):

$$
\sum_{j=1}^n k_j \otimes c_j = 0 \text{ in } K \otimes_R C \iff \exists (p, m, A, B) \text{ relation witness for } \bar{k} \text{ in } K,\ \bar{c} \in \operatorname{PP}_C(A, B).
$$

**Theorem 1 (`tor1_prod_iff_syzygy_ML`, `tor1_prod_iff_uniform_PPStab`).** For any ring $R$ and any class $\mathcal{S}$ of right $R$-modules, the following are equivalent:

1. $`\mathcal{F}_{\mathcal{S}}`$ is closed under arbitrary set-indexed direct products.
2. For every $X \in \mathcal{S}$ and every projective presentation $`0 \to K \to P \to X \to 0`$, the syzygy $K$ is $`\mathcal{F}_{\mathcal{S}}`$-Mittag-Leffler (i.e., $`\phi_K`$ is injective for every family in $`\mathcal{F}_{\mathcal{S}}`$).
3. (**Uniform pp-stabilization**) For every $X \in \mathcal{S}$, every projective presentation $`0 \to K \to P \to X \to 0`$, and every finite tuple $`\bar{k} \in K^n`$, there exists a **single** relation witness $(p, m, A, B)$ for $`\bar{k}`$ in $K$ such that for every $`C \in \mathcal{F}_{\mathcal{S}}`$ and every $`\bar{c} \in C^n`$,

$$
\sum_{j=1}^n k_j \otimes c_j = 0 \text{ in } K \otimes_R C \implies \bar{c} \in \operatorname{PP}_C(A, B).
$$

### 2.2 Cyclic and Simple Test Modules (Theorem 2)

For any class of cyclic right modules $`\mathcal{S} = \{R/I : I \in \mathcal{I}\}`$ (in particular all simple right modules, where $`\mathcal{I}`$ is the class of maximal right ideals, giving max-flat / $s$-flat left modules), $`\operatorname{Tor}_1^R(R/I, C) = 0`$ holds if and only if the multiplication map $`I \otimes_R C \to C`$ is injective (`tor1Zero_quotRightIdeal_iff`). Consequently, on $`\mathcal{F}_{\mathcal{S}}`$, the tensor vanishing condition simplifies to the elementary linear equation $`\sum_{j=1}^n k_j c_j = 0`$ in $C$:

**Theorem 2 (`cyclic_tor1_prod_iff`, `maxFlat_prod_iff`).** $`\mathcal{F}_{\mathcal{S}}`$ is closed under direct products if and only if for every $I \in \mathcal{I}$ and every $`\bar{k} \in I^n`$, there exists a single relation witness $(p, m, A, B)$ for $`\bar{k}`$ in $I$ such that for every $`C \in \mathcal{F}_{\mathcal{S}}`$ and $`\bar{c} \in C^n`$, $`\sum_{j=1}^n k_j c_j = 0`$ in $C$ implies $`\bar{c} \in \operatorname{PP}_C(A, B)`$.

### 2.3 Recovery of Chase's Theorem & Proposition 3.1 (Theorem 3)

**Theorem 3 (`fp_chase_recovery`).** If every $X \in \mathcal{S}$ is finitely presented (has a projective presentation with finitely generated syzygy $K$), then:

$$
\mathcal{F}_{\mathcal{S}} \text{ closed under direct products} \iff (\forall I,\ R^I \in \mathcal{F}_{\mathcal{S}}) \iff (\forall X \in \mathcal{S},\ X \text{ is } \mathrm{FP}_2).
$$

The implication $`(\forall I,\ R^I \in \mathcal{F}_{\mathcal{S}}) \implies \mathrm{FP}_2`$ follows directly from Theorem 1 applied to the class $\{R\}$ and a finite generating tuple of $K$.

### 2.4 Two Sharp Separation Theorems for Non-Finitely Presented Simple Modules (Theorems 4 and 5)

To demonstrate that Theorem 1 cannot be collapsed to either condition of Proposition 3.1 when $\mathcal{S}$ contains non-finitely presented simple modules, we construct two explicit counterexample rings over $`\mathcal{S} = \{\text{all simple right modules}\}`$ (max-flat modules):

**Theorem 4 (Sharp Separation 1: `monoidRing_sharp_separation`).** Let $`D_{\ge 0} = \{a/2^k : a, k \in \mathbb{N}\}`$ be the monoid of nonnegative dyadic rationals, and let $`R = \mathbb{F}_2[x^{D_{\ge 0}}]`$ be the dyadic monoid ring over $`\mathbb{F}_2`$.

1. $R$ is a commutative Bﾃｩzout domain (proved via Euclidean GCD on each grid $`2^{-K}\mathbb{N}`$, `bezout_pair_grid`, `monoidRing_bezout`). Hence every power $R^I$ is flat against every cyclic module $R/J$, so **$R^I$ is max-flat for every set $I$** (`monoidRing_powers_maxFlat`).
2. The augmentation ideal $`\mathfrak{m} = \{f \in R : f(0) = 0\}`$ is a **non-finitely-generated maximal ideal** (`augIdeal_isMaximal`, `augIdeal_not_fg`).
3. For each $n \in \mathbb{N}$, let $`J_n = \{f \in R : \forall q \in \operatorname{supp}(f),\ q > 1 - 1/2^{n+1}\}`$ and $`C_n = R/J_n`$. Every $`C_n`$ is **max-flat** (`monoidRing_Cn_maxFlat`): for $`M \neq \mathfrak{m}`$, maximality forces $`M + J_n = R`$ (`monoidRing_tor1_comaximal`), while for $`M = \mathfrak{m}`$, any element of $`\ker(\mathfrak{m} \otimes_R C_n \to C_n)`$ reduces to $`x^{q_0} \otimes \bar{h}`$ with $`q_0 + e_{\min}(h) > 1 - 1/2^{n+1}`$ and vanishes after shifting by a sufficiently small positive dyadic $r$.
4. Yet the product $`C = \prod_{n \in \mathbb{N}} C_n`$ is **not max-flat** (`monoidRing_prod_Cn_not_maxFlat`): the element $`x^1 \otimes (1 + J_n)_{n \in \mathbb{N}}`$ lies in $`\ker(\mathfrak{m} \otimes_R C \to C)`$ but maps to a nonzero class in the direct limit $`\varinjlim_{q > 0} C`$ (`DirLimC`), because for any dyadic $`r = a/2^k \in (0, 1]`$, $`1 - r \le 1 - 1/2^{k+1}`$ so $`x^{1-r} \notin J_k`$.

Thus $`(\forall I,\ R^I \in \mathcal{F}_{\mathcal{S}}) \not\implies (\mathcal{F}_{\mathcal{S}} \text{ closed under direct products})`$.

**Theorem 5 (Sharp Separation 2: `boolRing_maxFlat_closed_prod`, `boolRing_exists_non_fg_maxIdeal`).** Let $`B = \prod_{n \in \mathbb{N}} \mathbb{F}_2`$ be the countable product Boolean ring.

1. Every left $B$-module is flat against every cyclic module $B/I$ via the finite Boolean join $`e = a_1 \vee \dots \vee a_n \in I`$ (`boolRing_all_cyclicFlat`). Hence **max-flat left $B$-modules are closed under arbitrary direct products** (`boolRing_maxFlat_closed_prod`).
2. By Zorn's Lemma (proved from `Classical.choice` via Bourbaki窶展itt, `zorn_union`), the proper ideal of finitely supported sequences extends to a maximal ideal $M$ of $B$ that is **not finitely generated** (`boolRing_exists_non_fg_maxIdeal`), so the simple module $B/M$ is not finitely presented (let alone $`\mathrm{FP}_2`$).

Thus $`(\mathcal{F}_{\mathcal{S}} \text{ closed under direct products}) \not\implies (\forall X \in \mathcal{S},\ X \text{ is } \mathrm{FP}_2)`$.

## 3. Lean 4 Formalization Summary

- **File:** `ProductsRelativelyFlat.lean` (6,041 lines, Lean `v4.36.0`, `Init`-only, zero external imports).
- **Compilation:** `lean ProductsRelativelyFlat.lean` exits with code `0`, `0` errors, `0` warnings.
- **Built from first principles:** `RingData`, `AbGrp`, `LeftMod`, `RightMod`, `ProdLeftMod`, `finSum`, `FreeRightMod`, `IsProjectiveRight`, exact `TensorProd` with universal property `tensorLift`, `phiMap` and `phiMap_projective_injective`, `QuotAbGrp`, `tensor_right_exact`, Exact Equational Criterion `tensor_finSum_zero_iff`, `ProjPres`, `Tor1Zero` and presentation-independence `tor1Zero_iff_of_pres`, `zorn_union` (Bourbaki窶展itt), `BoolRing`, `Dyadic`, `MonoidRing`, Euclidean Bﾃｩzout GCD `bezout_pair_grid`, `C_mod`, and `DirLimC`.

### Verified Main Theorems and Axiom Audit

| Theorem | Statement Summary | `#print axioms` |
|---|---|---|
| `ProductsRelativelyFlat.tor1_prod_iff_syzygy_ML` | Product closure of $`\mathcal{F}_{\mathcal{S}}`$ $\iff$ syzygies are $`\mathcal{F}_{\mathcal{S}}`$-Mittag-Leffler | `[propext, Classical.choice, Quot.sound]` |
| `ProductsRelativelyFlat.tor1_prod_iff_uniform_PPStab` | Product closure of $`\mathcal{F}_{\mathcal{S}}`$ $\iff$ uniform pp-stabilization on $`\mathcal{F}_{\mathcal{S}}`$ | `[propext, Classical.choice, Quot.sound]` |
| `ProductsRelativelyFlat.cyclic_tor1_prod_iff` | Cyclic test modules specialization (linear equation $`\sum k_j c_j = 0`$) | `[propext, Classical.choice, Quot.sound]` |
| `ProductsRelativelyFlat.maxFlat_prod_iff` | Simple test modules (max-flat / $s$-flat) characterization | `[propext, Classical.choice, Quot.sound]` |
| `ProductsRelativelyFlat.fp_chase_recovery` | Recovery of Chase's theorem / Proposition 3.1 for finitely presented $\mathcal{S}$ | `[propext, Classical.choice, Quot.sound]` |
| `ProductsRelativelyFlat.monoidRing_sharp_separation` | Over $`\mathbb{F}_2[x^{D_{\ge 0}}]`$, $R^I$ max-flat for all $I$ yet max-flat not product-closed | `[propext, Classical.choice, Quot.sound]` |
| `ProductsRelativelyFlat.boolRing_maxFlat_closed_prod` | Over $`\prod_{n \in \mathbb{N}} \mathbb{F}_2`$, max-flat modules are closed under direct products | `[propext, Classical.choice, Quot.sound]` |
| `ProductsRelativelyFlat.boolRing_exists_non_fg_maxIdeal` | $`\prod_{n \in \mathbb{N}} \mathbb{F}_2`$ has a non-finitely-generated maximal ideal $M$ | `[propext, Classical.choice, Quot.sound]` |

## 4. Independent Python Verification

`verify_all.py` (Python 3 standard library only) executes live Lean 4 compilation, verifies `#print axioms` output and zero warnings/errors, enforces static hygiene and GFM math checks across all deliverables, and independently tests Euclidean Bﾃｩzout GCD on dyadic grids, the $`C_n = R / J_n`$ dyadic threshold obstruction for all $`r = a/2^k \in (0, 1]`$ ($`k \le 6`$), and Boolean join absorption on finite Boolean rings $`\mathbb{F}_2^m`$.

# Technical Report: Resolution of Question 46 (Hilbert Evolution Algebras)

**Target Catalog Entry:** `FORM-20857` (Part 7) — I. Kaygorodov, C. Martín González, and A. Viruel, *Evolution algebras: a survey of results and a list of open problems*, `arXiv:2610.22248` (October 2026), **Question 46** (`\label{q:hilbert}`).

**Scope Summary:** Negative resolution of Question 46 (Part 1: uniqueness of the natural orthonormal basis under dense square), sharp positive uniqueness theorem via $\ell^1$-independence, and structural classification of bounded automorphisms and bounded derivations (Question 46, Part 2) in the $\ell^1$-independent regime (spectral theory of the evolution operator remains open).

---

## 1. Problem Statement & Novelty Audit

Question 46 of `arXiv:2610.22248` states:

> **Question 46 (Hilbert evolution algebras).** *If the square of a Hilbert evolution algebra is dense, is its natural orthonormal basis unique up to permutation and unimodular scalars? Describe bounded derivations and automorphisms, and the spectral theory of the evolution operator.*

**Novelty Audit (through December 2026):**
- Checked against all prior `FORM-20857` PRs (`#2287`, `#3542`, `#3615`, `#3617`, `#4215`, `#4962`, `#4970`, `#4978`, `#4983`, `#4986`, `#4989`) and Zenodo items (Conjectures 7, 9, 10, 11; Questions 26, 42): zero overlap.
- Web search across arXiv, Zenodo, and literature on Hilbert evolution algebras (Vidal–Cadavid–Rodríguez 2022, 2023; Cadavid–Rodríguez–Vidal 2024): zero prior proof or counterexample for Question 46.

---

## 2. Mathematical Results

### 2.1. Negative Resolution of Question 46 (Part 1)

On the separable real Hilbert space $H = \ell^2(\mathbb{N}, \mathbb{R})$ with standard orthonormal basis $`\{e_n\}_{n \in \mathbb{N}}`$, define the commutative bilinear product

$$(x \cdot y)_0 = \frac{1}{2}(x_0 y_0 + x_1 y_1), \qquad (x \cdot y)_{k+1} = \frac{1}{2^{k+2}} x_{k+2} y_{k+2} \quad (k \ge 0).$$

Equivalently, on the natural orthonormal basis $`\{e_n\}`$:

$$e_0^2 = \frac{1}{2} e_0, \qquad e_1^2 = \frac{1}{2} e_0, \qquad e_n^2 = \frac{1}{2^n} e_{n-1} \quad (n \ge 2), \qquad e_i e_j = 0 \quad (i \ne j).$$

We prove the following properties:
1. **Contractive product** (`cexMul_contractive`): $`\|x \cdot y\|_2^2 \le \|x\|_2^2 \|y\|_2^2`$ for all $x, y \in \ell^2(\mathbb{N}, \mathbb{R})$.
2. **Hilbert–Schmidt evolution operator** (`counterexample_hilbert_schmidt`): $`\sum_{n=0}^{\infty} \|e_n^2\|_2^2 = \frac{1}{4} + \frac{1}{4} + \sum_{n=2}^{\infty} \frac{1}{4^n} = \frac{7}{12} \le 1`$.
3. **Non-degeneracy** (`counterexample_sq_nonzero`, `counterexample_annihilator_zero`): $`e_n^2 \ne 0`$ for all $n \in \mathbb{N}$, and $\mathrm{Ann}(H) = \{x \in H : \forall y \in H, \, x \cdot y = 0\} = \{0\}$.
4. **Dense square** (`counterexample_dense_square`): Every finitely supported vector $`z \in c_{00}(\mathbb{N})`$ is a single product $z = x \cdot y$ (taking $`x_0 = 2 z_0`$, $`x_1 = 0`$, $`x_{m+2} = 2^{m+2} z_{m+1}`$ for $m + 1 < N$, and $`y_n = 1`$ for $n < N + 2$). Hence even the set of single products $\{x \cdot y : x, y \in H\}$ is norm-dense in $H$.
5. **Failure of uniqueness** (`rotBasis_is_natural_orthonormal`, `rotBasis_not_equiv_std`, `pythagBasis_is_natural_orthonormal`, `pythagBasis_not_equiv`, `question46_part1_negative`): For every $(a, b) \in \mathbb{R}^2$ with $a^2 + b^2 = 1$,

   $$f_0 = a e_0 + b e_1, \qquad f_1 = -b e_0 + a e_1, \qquad f_n = e_n \quad (n \ge 2)$$

   is a natural orthonormal basis of $H$. Whenever $a \ne 0$ and $b \ne 0$ (in particular for the rational Pythagorean pair $(a, b) = (3/5, 4/5)$), $`\{f_n\}`$ is not equivalent to $`\{e_n\}`$ up to permutation and unimodular ($\pm 1$) scalars.

### 2.2. Functional-Analytic Mechanism & Sharp Positive Uniqueness Theorem

For any Hilbert evolution algebra $H$ on $\ell^2(\mathbb{N}, \mathbb{R})$ with natural orthonormal basis $`\{e_n\}`$ and continuous product, we establish the exact coordinate expansion (`mul_coord_eq_tsum`):

$$(x \cdot y)_k = \sum_{n=0}^{\infty} (x_n y_n) (e_n^2)_k \qquad (x, y \in \ell^2(\mathbb{N}, \mathbb{R}), \; k \in \mathbb{N}).$$

In finite dimensions, $\overline{H^2} = H$ is equivalent to linear independence of $`\{e_n^2\}`$. In infinite dimensions, dense range of the multiplication-envelope operator $T : \ell^1(\mathbb{N}) \to \ell^2(\mathbb{N})$, $`T(a) = \sum_n a_n e_n^2`$, decouples from injectivity ($\ker T = \{0\}$, i.e., $\ell^1$-linear independence of $`\{e_n^2\}`$).

**Theorem (`unique_natural_basis_of_L1Independent`):** If $`\{e_n^2\}`$ is $\ell^1$-linearly independent (`L1Independent A`), then every natural orthonormal basis $`\{f_k\}`$ of $A$ is equivalent to $`\{e_n\}`$ up to permutation and unimodular ($\pm 1$) scalars.

### 2.3. Bounded Automorphisms and Bounded Derivations (Question 46, Part 2)

For any $\ell^1$-independent Hilbert evolution algebra $A$ on $\ell^2(\mathbb{N}, \mathbb{R})$:
- **Theorem (`bounded_automorphism_monomial`):** Every bounded algebra automorphism $\varphi$ of $A$ is monomial: there exists a bijection $\sigma : \mathbb{N} \to \mathbb{N}$ and nonzero scalars $`c_n \in \mathbb{R}`$ such that $`\varphi(e_n) = c_n e_{\sigma(n)}`$ for all $n \in \mathbb{N}$.
- **Theorem (`bounded_derivation_diagonal`):** Every bounded derivation $D$ of $A$ is diagonal ($`D(e_n) = d_n e_n`$ for all $n$) and satisfies the graph scaling law $`d_k = 2 d_n`$ whenever $`(e_n^2)_k \ne 0`$.
- **Theorem (`bounded_derivation_vanishes_on_infinite_path`):** If there is an infinite directed path $p : \mathbb{N} \to \mathbb{N}$ with $p(0) = n$ and $`(e_{p(m)}^2)_{p(m+1)} \ne 0`$ for all $m \in \mathbb{N}$, then $`D(e_n) = 0`$. (In finite dimensions, diagonal derivations vanish on vertices reaching a cycle; in Hilbert evolution algebras, boundedness extends this vanishing to all infinite forward paths, even in acyclic digraphs.)

---

## 3. Lean 4 Formalization Architecture & Axiom Audit

- **File:** `HilbertEvolutionAlgebras.lean` (4,140 lines, standalone pure Lean 4 `v4.36.0`, `Init`-only, zero external imports).
- **From-First-Principles Foundation:**
  - Section 1: Exact rationals `Q` as a quotient of `PreQ`, ordered field axioms, Archimedean property.
  - Section 2: Cauchy reals `R` as Cauchy sequences over `Q` modulo equivalence, complete Archimedean ordered field, Cauchy completeness (`R.cauchy_complete`), Monotone Convergence Theorem (`R.monotone_converge`).
  - Section 3: Absolute summability (`NonnegSummable`, `AbsSummable`) and infinite series (`tsum`).
  - Section 4: The real Hilbert space `Ell2` ($\ell^2(\mathbb{N}, \mathbb{R})$) with inner product, Cauchy–Schwarz (`Ell2.cauchy_schwarz`), and Cauchy completeness (`Ell2.cauchy_complete`).
  - Section 5: `HilbertEvolutionAlgebra`, `IsNaturalOrthonormalBasis`, `BasisEquiv`, `DenseSquare`.
  - Section 6: Counterexample algebra, contractivity, Hilbert–Schmidt bound, non-degeneracy, dense square, $O(2)$ basis family, Pythagorean basis, `question46_part1_negative`.
  - Section 7: `mul_coord_eq_tsum`, `L1Independent`, `unique_natural_basis_of_L1Independent`.
  - Section 8: `BoundedLinear`, `BoundedAuto`, `BoundedDeriv`, `bounded_automorphism_monomial`, `bounded_derivation_diagonal`, `bounded_derivation_vanishes_on_infinite_path`.

- **Compilation & Axiom Audit:**
  `lean HilbertEvolutionAlgebras.lean` exits with code **0**, **0 errors**, **0 warnings**, and `#print axioms` reports only `[propext, Classical.choice, Quot.sound]` for all 8 exported main theorems:
  - `HilbertEvolution.Ell2.cauchy_complete`
  - `HilbertEvolution.counterexample_hilbert_schmidt`
  - `HilbertEvolution.counterexample_dense_square`
  - `HilbertEvolution.question46_part1_negative`
  - `HilbertEvolution.unique_natural_basis_of_L1Independent`
  - `HilbertEvolution.bounded_automorphism_monomial`
  - `HilbertEvolution.bounded_derivation_diagonal`
  - `HilbertEvolution.bounded_derivation_vanishes_on_infinite_path`

- **Independent Python Verification:**
  `verify_all.py` (stdlib-only) passes with exit code **0**, verifying exact rational identities, contractivity, Hilbert–Schmidt sum $7/12 < 1$, dense square products, Pythagorean natural orthonormal bases, static hygiene, and Lean 4 compilation.

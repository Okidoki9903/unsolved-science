# Technical Report: Complete Lean 4 Resolution of Open Problem 32 (FORM-20223)

## 1. Problem Identification

- **Benchmark ID:** `FORM-20223`
- **Source Paper:** A. Alrida Basheer, Katy D. Ahmad, and Rozina Ali, *"On Some Open Problems About n-Cyclic Refined Neutrosophic Rings And Number Theory"*, Journal of Neutrosophic and Fuzzy Systems (JNFS), Vol. 3, No. 2, pp. 37–42 (2022), DOI `10.54216/jnfs.030204`.
- **Target Open Problem:** **Open Problem 32** — *"Define complex inner product n-cyclic refined neutrosophic vector spaces."*
- **Status:** `SOLVED_COMPLETE` (for all $n \ge 1$, completely formalized in standalone pure Lean 4 `v4.36.0`).

## 2. Independent Novelty Audit

A systematic search conducted across `arxiv.org`, `zenodo.org`, `americaspg.com`, `digitalrepository.unm.edu`, and GitHub PRs on `Okidoki9903/unsolved-science` confirmed:
- Prior literature resolved only the $n = 1$ classical neutrosophic complex case $\mathbb{C}(I)$ (Çelik & Olgun, *"On The Classification of Neutrosophic Complex Inner Product Spaces"*) and real inner products (Open Problem 25, separately excluded).
- No prior paper or PR resolved Open Problem 32 for general $n \ge 1$ with the canonical group-ring $\ast$-involution, the $n \ge 3$ naive-conjugation obstruction theorem, the Peirce-module classification bijection, and the full suite of $K_n(I)$-valued inner product theorems.

## 3. Mathematical Resolution

Let $F$ be an ordered field, $K = F(i)$ its complex quadratic extension, $n \ge 1$, and $\omega \in K$ a unit-modulus primitive $n$-th root of unity ($|\omega|^2 = 1$, $\omega^n = 1$, $\omega^k \ne 1$ for $1 \le k < n$; for $F = \mathbb{R}$, $\omega = e^{2\pi i / n} \in \mathbb{C}$ exists for every $n \ge 1$).

### 3.1 Canonical $\ast$-Algebra Structure and Discrete Fourier Isomorphism

Representing $K_n(I) = \{ a_0 + \sum_{k=1}^n a_k I_k \mid a_k \in K \}$ with index $0 \in \mathrm{Fin}\, n$ denoting the cyclic identity $I_n$ and index $k \in \{1, \dots, n-1\}$ denoting $I_k$ (so $I_j I_k = I_{(j+k) \bmod n}$), the **canonical group-ring involution** is:
$$\left(a_0 + \sum_{k=0}^{n-1} a_k I_k\right)^{\ast} = \overline{a_0} + \sum_{k=0}^{n-1} \overline{a_{(n-k) \bmod n}} I_k.$$
The $n+1$ Fourier characters $\chi_0(x) = a_0$ and $\chi_m(x) = a_0 + \sum_{k=0}^{n-1} a_k \omega^{mk}$ ($m \in \mathrm{Fin}\, n$) define a $\ast$-algebra isomorphism $\Phi : K_n(I) \xrightarrow{\sim} K^{n+1}$ with explicit inverse DFT $\Psi = \mathrm{invDFT}$ (`chi_invDFT`, `invDFT_dft`). This yields $n+1$ mutually orthogonal self-adjoint idempotents $e_0, e_1, \dots, e_n$ forming a partition of unity (`partition_of_unity`, `spectral_expansion`).

### 3.2 Spectral Positive Cone and the $n \ge 3$ Obstruction Theorem

Define the spectral positive cone
$$K_n(I)_+ := \{ x \in K_n(I) \mid \chi_0(x) \in F_{\ge 0} \text{ and } \forall m \in \mathrm{Fin}\, n, \; \chi_m(x) \in F_{\ge 0} \}$$
and the partial order $x \preceq y \iff y - x \in K_n(I)_+$.

For $n \in \{1, 2\}$, naive coefficient-wise conjugation $x^\dagger = \overline{a_0} + \sum_k \overline{a_k} I_k$ coincides with $x^{\ast}$. For **every $n \ge 3$**, however:
- `naive_conj_obstruction`: $\chi_1(I_1 I_1^\dagger) = \omega^2 \notin F_{\ge 0}$ (since $|\omega^2|^2 = 1$ would force $\omega^2 = 1$, contradicting primitivity for $n \ge 3$).
- `no_naive_conj_inner_product`: No unital $K_n(I)$-module with a unit vector $u$ ($\langle u, u \rangle = 1$) can carry a spectrally positive, left $K_n(I)$-linear, $(\cdot)^\dagger$-conjugate-symmetric inner product for any $n \ge 3$.

### 3.3 Definition and Complete Classification Theorem

A **complex inner product $n$-cyclic refined neutrosophic vector space** (`CyclicInnerProduct`) is a unital $K_n(I)$-module $M$ equipped with $\langle \cdot, \cdot \rangle : M \times M \to K_n(I)$ satisfying:
1. Left additivity: $\langle x + y, z \rangle = \langle x, z \rangle + \langle y, z \rangle$.
2. Left $K_n(I)$-linearity: $\langle a \cdot x, y \rangle = a \langle x, y \rangle$.
3. $\ast$-Conjugate symmetry: $\langle x, y \rangle = \langle y, x \rangle^{\ast}$.
4. Spectral positivity: $\langle x, x \rangle \in K_n(I)_+$.
5. Positive definiteness: $\langle x, x \rangle = 0 \implies x = 0$.

Every unital $K_n(I)$-module $M$ decomposes into Peirce summands $M = M_0 \oplus \bigoplus_{m \in \mathrm{Fin}\, n} M_m$ ($M_0 = e_0 M$, $M_m = e_m M$), each a classical $K$-vector space (`peirce_decomp`). We prove an exact bijection (`toClassical0`, `toClassicalM`, `ofClassicalTuple`, `classification_roundtrip_cyclic`, `classification_roundtrip_classical0`, `classification_roundtrip_classicalM`) between `CyclicInnerProduct` structures on $M$ and $(n+1)$-tuples of classical complex inner products on $(M_0, (M_m)_{m \in \mathrm{Fin}\, n})$.

### 3.4 Fundamental Theorems and Canonical Extension $V \mapsto V_n(I)$

For all $n \ge 1$, we formalize:
- **$K_n(I)$-Valued Cauchy–Schwarz Inequality** (`cauchy_schwarz`): $\langle x, y \rangle \langle x, y \rangle^{\ast} \preceq \langle x, x \rangle \langle y, y \rangle$.
- **Parallelogram Law** (`parallelogram_law`): $\langle x + y, x + y \rangle + \langle x - y, x - y \rangle = 2\langle x, x \rangle + 2\langle y, y \rangle$.
- **Complex Polarization Identity** (`polarization_identity`): $4\langle x, y \rangle = \langle x + y, x + y \rangle - \langle x - y, x - y \rangle + i\langle x + iy, x + iy \rangle - i\langle x - iy, x - iy \rangle$.
- **Pythagorean Theorem** (`pythagorean_theorem`): $\langle x, y \rangle = 0 \implies \langle x + y, x + y \rangle = \langle x, x \rangle + \langle y, y \rangle$.
- **Bessel's Inequality** (`bessel_inequality`): For any finite orthonormal family $u_0, \dots, u_{k-1} \in M$, $\sum_{j=0}^{k-1} \langle x, u_j \rangle \langle x, u_j \rangle^{\ast} \preceq \langle x, x \rangle$.
- **Canonical Sesquilinear Extension** (`extIP`, `chi_extIP`, `canonicalExtension`): Any classical complex inner product space $(V, \langle \cdot, \cdot \rangle_V)$ induces a canonical `CyclicInnerProduct` on $V_n(I)$ given explicitly by $c_0 = \langle v_0, w_0 \rangle_V$ and
  $$c_k = \langle v_k, w_0 \rangle_V + \langle v_0, w_{(-k) \bmod n} \rangle_V + \sum_{j=0}^{n-1} \langle v_j, w_{(j-k) \bmod n} \rangle_V.$$

## 4. Formal Verification & Axiom Audit

- **Toolchain:** `leanprover/lean4:v4.36.0` (`Init`-only, zero external imports).
- **Principal File:** `OpenProblem32.lean` (zero errors, zero warnings).
- **Axioms (`#print axioms`):** All 16 audited principal theorems depend solely on standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`); `pythagorean_theorem` depends only on `Quot.sound`.
- **Verification Script:** `python verify_all.py` passes all static token audits, Lean 4 compilation and axiom checks, and independent numerical tests over $\mathbb{C}_n(I)$ for $n = 1, \dots, 10$.

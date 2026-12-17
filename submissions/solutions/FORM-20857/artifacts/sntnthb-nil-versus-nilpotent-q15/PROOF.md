# Technical Report — FORM-20857 (Part 9): Question 15 (`q:nil`)

## 1. Target Problem & Novelty Status

- **Source:** I. Kaygorodov, C. Martín González, and A. Viruel, *Evolution algebras: a survey of results and a list of open problems*, `arXiv:2610.22248` (October 2026), Section 3.1, **Question 15 (`q:nil`, Nil versus nilpotent)**:
  > Give a combinatorial characterisation of nil evolution algebras of arbitrary dimension in terms of $\Gamma(A,B)$. Is a finitely generated evolution algebra which is nil of bounded index (with respect to principal powers) necessarily nilpotent?
- **Novelty Audit (through December 2026):** Question 15 was checked against all prior PRs (#2287, #3542, #3615, #3617, #4215, #4962, #4970, #4978, #4983, #4986, #4989, #4991, #4993), Zenodo resolutions, and arXiv/web literature through December 2026. Prior results covered only finite-dimensional evolution algebras over fields (Casas–Ladra–Omirov–Rozikov 2014; Camacho–Gómez–Omirov–Turdibaev 2013; Elduque–Labra 2015), rings with nilpotent elements (Tian–Zou 2014), Hilbert evolution algebras with infinite sums (Cadavid–Rodriguez–Vidal 2024), and plenary powers (Proposition `prop:plenary` of `arXiv:2610.22248`). Both parts of Question 15 for arbitrary-dimensional algebraic evolution algebras over fields were genuinely open.
- **Resolution Status:** `SOLVED_COMPLETE` (both parts of Question 15 completely resolved over arbitrary fields — and more generally over arbitrary integral domains — with sharp quantitative bounds and companion sharpness/separation theorems).

## 2. Mathematical Proof Summary

Let $K$ be any integral domain (in particular, any field), and let $A$ be an evolution $K$-algebra of arbitrary dimension with natural basis $`B = \{e_i\}_{i \in I}`$ ($I$ an arbitrary index type) and structure constants $`\omega_{ij} \in K`$ (finitely supported in $j$ for each $i$). The associated directed graph $\Gamma(A, B)$ has vertex set $I$ and an edge $i \to j$ whenever $`\omega_{ij} \ne 0`$.

### Theorem 1 (Question 15, Part 1): Nil $\iff$ Acyclic

1. **($\Leftarrow$) Acyclic $\implies$ Nil (`acyclic_ppow_support_bound`, `acyclic_implies_nil`):**
   Let $x \in A$ be supported on a finite list $s$ of length $|s|$. By induction on $k \ge 0$, every nonzero coordinate $`[e_j](x^{k+1}) \ne 0`$ witnesses a directed walk $`v_0 \to v_1 \to \dots \to v_k = j`$ of length $k$ in $\Gamma(A, B)$ with $`v_0, \dots, v_{k-1} \in s`$. Taking $k = |s| + 1$, the pigeonhole principle forces a repeated vertex among $`v_0, \dots, v_{|s|} \in s`$, producing an oriented cycle. Hence $x^{|s|+2} = 0$.

2. **($\Rightarrow$) Nil $\implies$ Acyclic (`cycle_implies_not_nil`):**
   Suppose $\Gamma(A, B)$ contains an oriented cycle. By well-ordering on $\mathbb{N}$, choose an oriented cycle $`v_0 \to v_1 \to \dots \to v_r = v_0`$ of minimum length $r \ge 1$. Minimality forces $`v_0, \dots, v_{r-1}`$ to be pairwise distinct and chordless: the only edges among $`\{v_0, \dots, v_{r-1}\}`$ are $`v_t \to v_{(t+1) \bmod r}`$. Set $`x = \sum_{t=0}^{r-1} e_{v_t} \in A`$. Because $`e_w \cdot x = 0`$ for every $`w \notin \{v_0, \dots, v_{r-1}\}`$, we have for every $k \ge 1$ and $t \in \{0, \dots, r-1\}$:

   $$[e_{v_t}](x^{k+1}) = [e_{v_{(t-1)\bmod r}}](x^k) \cdot \omega_{v_{(t-1)\bmod r},\, v_t}.$$

   Since $K$ is an integral domain and $`[e_{v_t}](x^1) = 1 \ne 0`$, induction yields $`[e_{v_t}](x^k) \ne 0`$ for all $k \ge 1$, so $x$ is not nil.

### Theorem 2 (Question 15, Part 2): Bounded Principal Nil Index $\iff$ Bounded Walk Length $\iff$ Right Nilpotent $\iff$ Nilpotent

Fix $m \ge 1$.

1. **($x^m = 0 \;\forall x \implies$ no directed walk of length $m - 1$, `nilOfIndex_implies_no_walk`):**
   By Theorem 1, $\Gamma(A, B)$ is acyclic. If $m = 1$ and $u \in I$ exists, $`e_u^1 = e_u \ne 0`$. If $m \ge 2$ and $`v_0 \to v_1 \to \dots \to v_{m-1}`$ is a directed walk of length $m - 1$, acyclicity forces $`v_0, \dots, v_{m-1}`$ to be pairwise distinct with no backward or loop edges ($`\omega_{v_a, v_b} = 0`$ whenever $b \le a$). Set $`x = \sum_{t=0}^{m-2} e_{v_t}`$. By induction on $k \in \{0, \dots, m - 1\}$:
   - $`[e_{v_j}](x^{k+1}) = 0`$ for all $j < k$, and
   - $`[e_{v_k}](x^{k+1}) \ne 0`$ (as the unique surviving term in the sum for $`[e_{v_k}](x^k \cdot x)`$ is $i = k - 1$).
   At $k = m - 1$, this yields $`[e_{v_{m-1}}](x^m) \ne 0`$, contradicting $x^m = 0$.

2. **(No walk of length $m - 1 \implies A^{\langle m \rangle} = 0$, `no_walk_implies_rightNilpotent`):**
   Every nonzero coordinate $`[e_j](y) \ne 0`$ of $y \in A^{\langle k \rangle}$ witnesses a directed walk of length $k - 1$ ending at $j$.

3. **(No walk of length $m - 1 \implies A^{2^{m-2}+1} = 0$ for $m \ge 2$, `no_walk_implies_full_nilpotent`):**
   By induction on $r \ge 0$, for every $k \ge 2^r + 1$ and $y \in A^k$, any nonzero coordinate $`[e_j](y) \ne 0`$ witnesses a directed walk of length $r + 1$ ending at $j$ (in a product $A^a A^b$ with $a + b = k \ge 2^{r+1} + 1$, at least one of $a, b$ is $\ge 2^r + 1$). Setting $r = m - 2$ gives $A^{2^{m-2}+1} = 0$.

4. **($A$ nilpotent $\implies A$ nil of bounded principal index, `nilOfBoundedIndex_iff_nilpotent`):**
   Immediate since $x^k \in A^{\langle k \rangle} \subseteq A^k$ for all $k \ge 1$.

Notice that **no finite-generation hypothesis is required** for the implication "nil of bounded principal index $\implies$ nilpotent" over fields/integral domains.

### Companion Results

- **Necessity of bounded index (`rayAlg_*`):** Over any integral domain $K$, the infinite-dimensional ray algebra $`A_\infty`$ on $I = \mathbb{N}$ with $`e_n^2 = e_{n+1}`$ is $1$-generated by $`e_0`$, acyclic (hence nil by Theorem 1), yet has walks of every length (hence neither nil of bounded index nor nilpotent).
- **Sharpness of $2^{m-2} + 1$ (`chainAlg_*`):** For every $n \ge 1$ ($m = n + 1$), the $n$-dimensional chain algebra $`E_n`$ on $I = \mathrm{Fin}\,n$ with $`e_i^2 = e_{i+1}`$ ($i < n - 1$), $`e_{n-1}^2 = 0`$, satisfies $x^{n+1} = 0$ for all $x$, $`E_n^{2^{n-1}+1} = 0`$, and $`e_{n-1} \in E_n^{2^{n-1}}`$ so $`E_n^{2^{n-1}} \ne 0`$.
- **Why rings with nilpotent elements differ (`TZ14`):** Our proofs use only the integral-domain property ($a \ne 0 \land b \ne 0 \implies ab \ne 0$) and never multiplicative inverses. Over commutative rings with nilpotent elements, edge-weight products along a walk can vanish while individual edges are nonzero, which explains why Tian–Zou's counterexamples require nilpotent scalars.

## 3. Lean 4 Formalization Inventory

- **File:** `NilVersusNilpotent.lean` (1,563 lines, Lean 4 `v4.36.0`, `Init`-only, zero external imports).
- **Compilation:** `lean NilVersusNilpotent.lean` exits with code 0, 0 errors, 0 warnings.
- **Axioms (`#print axioms`):** Every theorem below depends solely on `[propext, Classical.choice, Quot.sound]`.

| Lean Theorem | Statement |
| --- | --- |
| `EvolutionNil.EvoAlg.nil_iff_acyclic` | $A$ nil $\iff \neg A.\mathrm{HasCycle}$ (integral domains, arbitrary `I : Type u`) |
| `EvolutionNil.EvoAlg.nil_iff_acyclic_field` | Field specialization of `nil_iff_acyclic` |
| `EvolutionNil.EvoAlg.nilOfIndex_tfae` | For $m \ge 1$: nil of index $\le m \iff$ no walk of length $m - 1 \iff A^{\langle m \rangle} = 0$ |
| `EvolutionNil.EvoAlg.nilOfIndex_implies_full_nilpotent` | For $m \ge 2$: nil of index $\le m \implies A^{2^{m-2}+1} = 0$ |
| `EvolutionNil.EvoAlg.nilOfBoundedIndex_iff_nilpotent` | Nil of bounded principal index $\iff$ nilpotent (integral domains) |
| `EvolutionNil.EvoAlg.nilOfBoundedIndex_iff_nilpotent_field` | Field specialization of `nilOfBoundedIndex_iff_nilpotent` |
| `EvolutionNil.EvoAlg.rayAlg_one_generated` | Every element of `rayAlg K` lies in the subalgebra generated by $`e_0`$ |
| `EvolutionNil.EvoAlg.rayAlg_isNil` | `rayAlg K` is nil |
| `EvolutionNil.EvoAlg.rayAlg_not_nilOfIndex` | `rayAlg K` is not nil of bounded index for any $m \ge 1$ |
| `EvolutionNil.EvoAlg.rayAlg_not_nilpotent` | `rayAlg K` is not nilpotent |
| `EvolutionNil.EvoAlg.chainAlg_nilOfIndex` | `chainAlg K n` is nil of principal index $\le n + 1$ |
| `EvolutionNil.EvoAlg.chainAlg_nilpotentOfIndex` | `chainAlg K n` satisfies $A^{2^{n-1}+1} = 0$ ($n \ge 1$) |
| `EvolutionNil.EvoAlg.chainAlg_not_nilpotentOfIndex` | `chainAlg K n` satisfies $A^{2^{n-1}} \ne 0$ ($n \ge 1$) |

## 4. Independent Computational Verification

`verify_all.py` (Python 3 stdlib only) independently verifies:
1. All $512$ evolution algebras of dimension $3$ over $`\mathbb{F}_2`$ exhaustively (exact agreement with Theorems 1 and 2, shortest-cycle witnesses, and longest-walk witnesses).
2. $300$ random evolution algebras of dimensions $4$ and $5$ over $`\mathbb{F}_2`$, $`\mathbb{F}_3`$, $`\mathbb{F}_5`$, and $\mathbb{Q}$.
3. The sharpness chain algebras $`E_1, \dots, E_6`$ and truncated ray algebra $`A_\infty`$.
4. Static hygiene (zero external imports, zero banned tokens, exact `lean-toolchain`).
5. Live Lean 4 compilation and axiom verification when `lean` is on `PATH`.

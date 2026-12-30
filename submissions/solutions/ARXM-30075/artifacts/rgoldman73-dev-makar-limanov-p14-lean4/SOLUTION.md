# Complete Resolution of Makar-Limanov's Problem 14 (`ARXM-30075`)
*(Leonid Makar-Limanov, Problem 14 in "Open problems of the conference Automorphisms of Affine Spaces", Radboud University Nijmegen, July 2009, `arXiv:0909.1462v1`)*

All theorems below are machine-checked in Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) in `ARXM30075.lean` (87 declarations) using standard Mathlib `FreeAlgebra`, `Algebra.TensorProduct` (`⊗[R]`), `AlgEquiv` (`≃ₐ[R]`), and `RingEquiv` (`≃+*`), with zero `sorry`, zero `native_decide`, zero vacuous hypotheses, and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Problem Statement (`arXiv:0909.1462v1`, Problem 14)

> **Problem 14 (Leonid Makar-Limanov).** *Let $A, B$ be rings. Suppose that $A \otimes B = F_n$, a free associative algebra of rank $n$. Does it imply that $A, B$ are both free associative algebras too?*

## Answer: **Yes** — Free Associative Algebras Are Tensor-Indecomposable

We prove the stronger structural theorem that for **every** commutative integral domain $R$ (in particular, **every field $k$** of arbitrary characteristic and **$R = \mathbb{Z}$** for arbitrary unital associative rings) and **every** linearly ordered index type $\alpha$ (in particular, $\alpha = \mathrm{Fin}\ n$ for every rank $n \in \mathbb{N}$):

> **Theorem (`ARXM30075.freeAlgebra_tensor_indecomposable_domain`).** Let $R$ be a commutative integral domain, $\alpha$ a linearly ordered type, and $A, B$ associative unital $R$-algebras such that
> $$A \otimes_R B \;\simeq_{\mathrm{Alg}[R]}\; R\langle \alpha \rangle.$$
> Then either
> $$A \simeq_{\mathrm{Alg}[R]} R \quad\text{and}\quad B \simeq_{\mathrm{Alg}[R]} R\langle \alpha \rangle,$$
> or
> $$A \simeq_{\mathrm{Alg}[R]} R\langle \alpha \rangle \quad\text{and}\quad B \simeq_{\mathrm{Alg}[R]} R.$$

Since $R \simeq_{\mathrm{Alg}[R]} R\langle \mathrm{Fin}\ 0 \rangle$ is the free associative $R$-algebra of rank $0$, **both $A$ and $B$ are necessarily free associative algebras** (one of rank $0$ and one of rank $n$).

### Specializations Formalized Directly
1. **Field case (`ARXM30075.makarLimanov_problem14_field`):** For every field $k$ (arbitrary characteristic), every rank $n \in \mathbb{N}$, and all $k$-algebras $A, B$ with $A \otimes_k B \simeq_{\mathrm{Alg}[k]} k\langle X_1, \dots, X_n \rangle$, one factor is isomorphic to $F_0(k) = k\langle \mathrm{Fin}\ 0 \rangle$ and the other to $F_n(k) = k\langle \mathrm{Fin}\ n \rangle$.
2. **Arbitrary unital rings over $\mathbb{Z}$ (`ARXM30075.makarLimanov_problem14_rings`):** For all associative unital rings $A, B$ with $A \otimes_{\mathbb{Z}} B \simeq_{\mathrm{Ring}} \mathbb{Z}\langle X_1, \dots, X_n \rangle$, one factor is ring-isomorphic to $\mathbb{Z}\langle \mathrm{Fin}\ 0 \rangle$ and the other to $\mathbb{Z}\langle \mathrm{Fin}\ n \rangle$.

---

## Proof Overview (100% Self-Contained, Characteristic-Free)

1. **Deg-Lex Leading Monomials in $k\langle \alpha \rangle \cong \mathrm{MonoidAlgebra}\ k\ (\mathrm{FreeMonoid}\ \alpha)$:**
   Equip $\mathrm{List}\ \alpha$ with the strict length-first lexicographic (ShortLex / deg-lex) linear order. Word concatenation is strictly monotone on both sides, so for all nonzero $f, g \in k\langle \alpha \rangle$:
   $$\mathrm{lm}(f \cdot g) = \mathrm{lm}(f) \cdot \mathrm{lm}(g), \qquad \deg(f \cdot g) = \deg(f) + \deg(g).$$
   Consequently, every $u \in k\langle \alpha \rangle$ with $\deg(u) \ge 1$ has strictly increasing power degrees $\deg(u^m) = m \deg(u)$, so $\{1, u, u^2, \dots\}$ is $k$-linearly independent.

2. **Commuting Words Uniqueness (`comm_word_unique_of_length`):**
   For any fixed nonempty word $w \in \mathrm{List}\ \alpha$ and any length $L \in \mathbb{N}$, there is **at most one** word $v$ of length $L$ satisfying $v w = w v$ (proved by strong induction on $L$: for $L \le |w|$, $v$ must equal the length-$L$ prefix of $w$; for $L > |w|$, $w$ is a prefix of $v$, reducing $L$ to $L - |w|$). Hence the set of words of length $\le N$ commuting with $w$ has cardinality at most $N + 1$.

3. **Leading-Word Subspace Dimension Bound (`finrank_le_card_of_leadWord_mem`):**
   If $V$ is a finite-dimensional $k$-subspace of $k\langle \alpha \rangle$ such that every nonzero element of $V$ has its leading monomial in a finite set $T$, then $\dim_k V \le |T|$ (proved by induction on $|T|$ using the kernel of the coordinate functional at any realized leading word $w_0 \in T$).

4. **No Two Algebraically Independent Commuting Elements (`not_comm_linIndep_powers`):**
   Suppose $u, v \in k\langle \alpha \rangle$ commute ($uv = vu$), have positive degrees $p = \deg(u) \ge 1$, $q = \deg(v) \ge 1$, and $\{u^i v^j : 0 \le i, j \le p + q\}$ is $k$-linearly independent over $k$. Set $K = p + q$ and consider the $(K+1)^2$-dimensional span $V$ of $\{u^i v^j : 0 \le i, j \le K\}$. Every nonzero element $h \in V$ commutes with $u$ and has $\deg(h) \le K(p + q) = K^2$, so $\mathrm{lm}(h)$ commutes with $\mathrm{lm}(u) \ne []$ and has length $\le K^2$. By Steps 2 and 3,
   $$(K + 1)^2 \le K^2 + 1,$$
   contradicting $K = p + q \ge 2$.

5. **Unified Integral-Domain Proof (`freeAlgebra_tensor_indecomposable_domain`):**
   Let $R$ be any commutative integral domain and $K = \mathrm{Frac}(R)$ its fraction field. The augmentation $\varepsilon : R\langle \alpha \rangle \to R$ induces $R$-algebra retractions $\varepsilon_A : A \to R$ and $\varepsilon_B : B \to R$. If neither $A$ nor $B$ equals $R$, pick $a_0 \in A \setminus R\cdot 1_A$ and $b_0 \in B \setminus R\cdot 1_B$; subtracting their augmentation images yields nonzero elements $a \in \ker(\varepsilon_A)$ and $b \in \ker(\varepsilon_B)$. Embedding $R\langle \alpha \rangle \hookrightarrow K\langle \alpha \rangle \cong \mathrm{MonoidAlgebra}\ K\ (\mathrm{FreeMonoid}\ \alpha)$ via `toMonoidAlg` (`toMonoidAlg_injective`), the images $u = \mathrm{emb}(\Phi(a \otimes 1))$ and $v = \mathrm{emb}(\Phi(1 \otimes b))$ commute, are nonzero (detected via the retractions $\mathrm{id}_A \otimes \varepsilon_B$ and $\varepsilon_A \otimes \mathrm{id}_B$), and have positive degree (their constant term is $0$ by `toMonoidAlg_coeff_one`). Hence $\{u^i\}_{i < M}$ and $\{v^j\}_{j < M}$ are $K$-linearly independent for $M = \deg(u) + \deg(v) + 1$, admitting dual coordinate maps $\varphi, \psi : K\langle \alpha \rangle \to_K K^M$ (`exists_dual_coords`). Given any $K$-linear relation $\sum c_{i,j} u^i v^j = 0$, clearing denominators in $K = \mathrm{Frac}(R)$ gives an $R$-linear relation $\sum r_{i,j} (a^i \otimes_R b^j) = 0$ in $A \otimes_R B$; applying the lifted $R$-linear bilinear functional $L(x \otimes y)_{i,j} = \varphi(f_A(x))_i \, \psi(f_B(y))_j$ extracts $r_{i,j} = 0$, hence $c_{i,j} = 0$. This yields $K$-linear independence of $\{u^i v^j : 0 \le i, j < M\}$, contradicting Step 4.

## Honest Scope and Limitations
`ARXM-30075` (`arXiv:0909.1462v1`) collects 14 distinct open problems from the 2009 Nijmegen conference *Automorphisms of Affine Spaces*. This submission gives a complete, machine-checked, unconditional resolution of **Problem 14 (Leonid Makar-Limanov)** for unital associative algebras over all fields, all commutative integral domains, and all unital associative rings ($\mathbb{Z}$). It does not address non-unital rings or mixed-base tensor products over a smaller base ring (e.g., $\mathbb{Z}_{(2)} \otimes_{\mathbb{Z}} \mathbb{Z}[1/2]\langle X\rangle \cong \mathbb{Q}\langle X\rangle$). The remaining 13 open problems of the collection (such as Keller maps, locally nilpotent derivations, Wright's amalgamated product questions, and Zhao's Mathieu subspace conjectures) remain open.

## Reproduction
From the repository root with Lean `v4.36.0` and the `formal/` Mathlib cache installed:
```bash
python3 tools/lean_check.py submissions/solutions/ARXM-30075/artifacts/rgoldman73-dev-makar-limanov-p14-lean4/ARXM30075.lean
```

## References
- A. van den Essen et al. (eds.), *Open problems of the conference Automorphisms of Affine Spaces*, Radboud University Nijmegen, July 2009, Problem 14 (L. Makar-Limanov), [arXiv:0909.1462v1](https://arxiv.org/abs/0909.1462v1).

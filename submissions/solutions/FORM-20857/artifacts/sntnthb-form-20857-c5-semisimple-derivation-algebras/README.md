# Semisimple Derivation Algebras of Finite-Dimensional Evolution Algebras (`FORM-20857`, Conjecture 5)

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

This repository resolves **Conjecture 5 (`\label{c:so}`, *Semisimple derivation algebras*)** of Ivan Kaygorodov, Cándido Martín González, and Antonio Viruel, *Evolution algebras: a survey of results and a list of open problems* ([arXiv:2610.22248](https://arxiv.org/abs/2610.22248)):

> Let $k$ be algebraically closed of characteristic $0$. If $\mathrm{Der}(A)$ is semisimple for a finite-dimensional evolution algebra $A$, then $\mathrm{Der}(A) \cong \bigoplus_i \mathfrak{so}_{m_i}$ with $m_i \ge 3$.

The proof is formalized end-to-end in standalone pure Lean 4 (`v4.36.0`, zero external imports) and independently verified over exact rationals (`fractions.Fraction`) in Python.

---

## Proof Summary (Four Steps)

Let $A$ be an $n$-dimensional evolution algebra over an algebraically closed field $k$ of characteristic $0$ with natural basis $e_1, \dots, e_n$, $e_i e_j = 0$ ($i \ne j$), and $e_i^2 = \sum_{m=1}^n \omega_{im} e_m$.

1. **Non-degeneracy ($\mathrm{Ann}(A) = 0$):** If $Z := \mathrm{Ann}(A) = \mathrm{span}\{e_i : e_i^2 = 0\} \ne 0$, then either $A^2 + Z \subsetneq A$ produces a non-zero square-zero abelian ideal $\{D \in \mathrm{Der}(A) : \mathrm{im}(D) \subseteq Z,\, D(A^2 + Z) = 0\}$, or $A = A^2 \oplus Z$ yields a non-zero central ideal $k \cdot \pi_Z$. Either case contradicts semisimplicity of $\mathrm{Der}(A)$, so $e_i^2 \ne 0$ for all $i$.
2. **Ray-block decomposition:** Equivalence $i \sim j \iff k e_i^2 = k e_j^2$ partitions $\{1, \dots, n\}$ into blocks $C_r$ with representatives $r \in R$, spans $W_r = \mathrm{span}\{e_i : i \in C_r\}$, scalars $e_i^2 = c_i e_r^2$ ($c_i \ne 0$), and diagonal symmetric bilinear forms $b_r(e_i, e_j) = c_i \delta_{ij}$. Every $D \in \mathrm{Der}(A)$ preserves each $W_r$ and satisfies $D|_{W_r} = \lambda_r(D) I_{W_r} + S_r$ with $S_r \in \mathfrak{so}(W_r, b_r)$. Perfection $[\mathrm{Der}(A), \mathrm{Der}(A)] = \mathrm{Der}(A)$ forces $\lambda_r(D) = D_{rr} = 0$, giving

$$\mathrm{Der}(A) \cong \bigoplus_{r \in R} \mathfrak{g}_r, \qquad \mathfrak{g}_r := \{S \in \mathfrak{so}(W_r, b_r) : S(U_r) = 0\},$$

where $U_r := \mathrm{span}\{\pi_{W_r}(e_\alpha^2) : \alpha \in R\} \subseteq W_r$.

3. **Radical trichotomy:** For each block $r \in R$ and radical $R_r := U_r \cap U_r^\perp$, the Lie ideal $\mathfrak{n}_r := \{S \in \mathfrak{g}_r : S(U_r^\perp) \subseteq R_r\}$ satisfies $[\mathfrak{n}_r, [\mathfrak{n}_r, \mathfrak{n}_r]] = 0$, forcing $\mathfrak{n}_r = 0$. Testing rank-2 skew operators $T(x) = b_r(v, x) r_0 - b_r(r_0, x) v$ with $r_0 \in R_r \setminus \{0\}$ and $v = S_0(e_j) \in U_r^\perp$ proves that either $\mathfrak{g}_r = 0$ or $R_r = 0$.
4. **Orthonormalization and dimension lower bound $m_r \ge 3$:** Restricting to active blocks $R^+ := \{r \in R : \mathfrak{g}_r \ne 0\}$, the restriction of $b_r$ to $U_r^\perp$ is non-degenerate of dimension $m_r := \dim U_r^\perp$. Algebraic closure and characteristic $0$ give a $b_r$-orthonormal basis of $U_r^\perp$, yielding $\mathfrak{g}_r \cong \mathfrak{so}(m_r, k)$. Since $\mathfrak{so}_0 = \mathfrak{so}_1 = 0$ and $\mathfrak{so}_2$ is abelian, every active block has $m_r \ge 3$, establishing

$$\mathrm{Der}(A) \cong \bigoplus_{r \in R^+} \mathfrak{so}(m_r, k) \qquad (m_r \ge 3).$$

---

## Repository Contents

| File | Purpose |
| :--- | :--- |
| [SemisimpleDerEvolution.lean](SemisimpleDerEvolution.lean) | Standalone pure Lean 4 (`v4.36.0`) formalization (4,957 lines, zero external imports) |
| [verify_all.py](verify_all.py) | Exact rational (`fractions.Fraction`) verification suite (Python stdlib only) |
| [paper/semisimple_der_evolution.tex](paper/semisimple_der_evolution.tex) | Self-contained mathematical writeup |
| [lean-toolchain](lean-toolchain) | Pins `leanprover/lean4:v4.36.0` |
| [CITATION.cff](CITATION.cff), [.zenodo.json](.zenodo.json), [LICENSE](LICENSE) | Citation, Zenodo metadata, and MIT license |

---

## Formalized Theorems (`SemisimpleDerEvolution.lean`)

All declarations are checked from first principles in pure Lean 4 core (`v4.36.0`, zero external imports, zero custom axioms, zero warnings):

| Theorem | Formal Statement Summary |
| :--- | :--- |
| `killingFormNonDegenerate_implies_no_abelian_ideal` | Non-degenerate Killing form implies no non-zero abelian ideal |
| `killingFormNonDegenerate_implies_perfect` | Non-degenerate Killing form implies $[\mathrm{Der}(A), \mathrm{Der}(A)] = \mathrm{Der}(A)$ |
| `no_abelian_ideal_implies_nondeg` | Absence of non-zero abelian ideals forces $\omega_i \ne 0$ for all $i$ |
| `derIsoDirectSumBlocks` | Constructs $\mathrm{Der}(A) \cong \bigoplus_{r \in R} \mathfrak{g}_r$ |
| `block_g_zero_or_U_nondeg` | Proves $\mathfrak{g}_r = 0$ or $U_r \cap U_r^\perp = 0$ on every block |
| `extract_onb_of_nondeg` | Orthonormal basis extraction for non-degenerate symmetric forms |
| `block_iso_so_of_nondeg` | Establishes $\mathfrak{g}_r \cong \mathfrak{so}(m_r)$ when $U_r \cap U_r^\perp = 0$ |
| `so_dim_ge_three` | Excludes $m \in \{0, 1, 2\}$ when $\mathfrak{so}_m$ is non-zero with no abelian ideal |
| `directSumBlocksIsoActive` | Filters out inactive ($0$) blocks from the direct sum |
| `conjecture5_from_no_abelian_ideal_and_perfect` | Full classification assuming perfection and no abelian ideals |
| `conjecture5_semisimple_derivation_algebra` | **Main Theorem:** Full statement of Conjecture 5 (`arXiv:2610.22248`) |

Exact `#print axioms` verification output (exit code `0`):

```text
'conjecture5_semisimple_derivation_algebra' depends on axioms: [propext, Classical.choice, Quot.sound]
'conjecture5_from_no_abelian_ideal_and_perfect' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Reproducing the Checks

```bash
# 1. Verify the standalone Lean 4.36.0 formalization
elan run leanprover/lean4:v4.36.0 lean SemisimpleDerEvolution.lean

# 2. Run the exact rational Python verification suite (stdlib only)
python verify_all.py
```

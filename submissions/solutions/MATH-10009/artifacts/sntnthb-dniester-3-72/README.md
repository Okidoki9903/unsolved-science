# Negative Resolution of Dniester Notebook Problem 3.72 (M. V. Sapir)

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0-blue)](https://lean-lang.org/)
[![Dependencies](https://img.shields.io/badge/Dependencies-Init--only%20(zero%20external)-brightgreen)](#verification)

A complete, standalone Lean 4 (`v4.36.0`, `Init`-only) negative resolution of **Problem 3.72** (M. V. Sapir) from *The Dniester Notebook: Unsolved Problems in the Theory of Rings and Modules* (4th edition, 1993):

> **Problem 3.72** (M. V. Sapir): Let $k$ be a field of characteristic $0$, and let $R$ be a $k$-algebra. Do there exist an extension field $`F_R \supseteq k`$, and an algebra $`A_R \supseteq R`$ finite dimensional over $`F_R`$ such that every family of elements of $R$, which becomes linearly dependent upon some embedding of the $k$-algebra $R$ into an algebra finite dimensional over some field extension of $k$, is linearly dependent in $`A_R`$? It is not even clear whether, for any two finite subsets $`U_1, U_2 \subseteq R`$, which are linearly dependent in algebras $`A_1, A_2 \supseteq R`$ finite dimensional over extension fields $`F_1, F_2 \supseteq k`$, it is possible to make $`U_1, U_2`$ simultaneously linearly dependent in some algebra $A \supseteq R$ finite dimensional over some extension field $F \supseteq k$.

**Answer: No** — to **both** the main question and the weaker two-subset question, unconditionally over **every** field $k$ (in particular, every field of characteristic $0$).

## Main Result

Over any field $k$, let $R = \operatorname{SapirR}(k)$ be the $9$-dimensional **unital commutative associative** $k$-algebra with basis $`\{1, a, b, c, d, e, f_1, f_2, g\}`$, identity $1$, and nonzero radical products

$$
a^2 = c^2 = e, \qquad ab = ba = f_1, \qquad cd = dc = f_2, \qquad b^2 = d^2 = g,
$$

with all other radical products $0$ (so $`R_0^3 = 0`$). Consider the two $2$-element subsets $`U_1 = \{a, b\}`$ and $`U_2 = \{c, d\}`$:

1. **Individual linear dependence over $k(t)$ (`phi1_dep_ab`, `phi2_dep_cd`):** Each of $`U_1`$ and $`U_2`$ becomes $k(t)$-linearly dependent under an explicit unital $k$-algebra embedding ($`\phi_1`$ and $`\phi_2 = \phi_1 \circ \sigma`$) of $R$ into a $6$-dimensional unital commutative associative $k(t)$-algebra $A = \operatorname{WitnessA}(k)$.
2. **Impossibility of simultaneous linear dependence (`no_simultaneous_dependence`, `dniester_3_72_disproof`, `dniester_3_72_char_zero`):** For **every** field extension $F \supseteq k$, **every** $F$-algebra $B$ (without assuming finite-dimensionality, unitality, associativity, or commutativity), and **every** injective $k$-algebra homomorphism $\iota : R \hookrightarrow B$, simultaneous $F$-linear dependence of $`\iota(U_1)`$ and $`\iota(U_2)`$ yields $\lambda, \mu \in F$ with $\iota(b) = \lambda \iota(a)$ and $\iota(d) = \mu \iota(c)$, forcing $\lambda^2 \iota(e) = \iota(g) = \mu^2 \iota(e)$, hence $\lambda = \pm \mu$ and $`\iota(f_1) = \iota(f_2)`$ or $`\iota(f_1 + f_2) = 0`$, contradicting injectivity.

## Repository Contents

| File | Description |
|---|---|
| `Dniester372.lean` | Standalone Lean 4 (`v4.36.0`, `Init`-only, 2,112 lines) formalization of $k[t]$, $k(t)$, $R$, $A$, $`\phi_1, \phi_2`$, `no_simultaneous_dependence`, `dniester_3_72_disproof`, and `dniester_3_72_char_zero` |
| `verify_all.py` | Independent Python 3 (stdlib-only) verification of $R$, $A$, $`\phi_1, \phi_2`$, exhaustive finite-field obstruction checks over $`\mathbb{F}_p`$ ($p \in \{2, 3, 5, 7, 11\}$), and source hygiene |
| `REPORT.md` | Complete mathematical exposition, 1993–2026 literature audit, and Lean 4 formalization map |
| `lean-toolchain` | Pinned Lean 4 toolchain (`leanprover/lean4:v4.36.0`) |

## Verification

```bash
lean Dniester372.lean
python3 verify_all.py
```

Both commands exit with code `0` with zero warnings and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

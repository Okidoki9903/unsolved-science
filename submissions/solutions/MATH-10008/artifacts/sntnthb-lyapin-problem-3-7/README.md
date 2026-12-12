# Complete Resolution of Lyapin's Notebook Problem 3.7 (A. A. Borisov)

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0-blue)](https://lean-lang.org/)
[![Dependencies](https://img.shields.io/badge/Dependencies-Init--only%20(zero%20external)-brightgreen)](#verification)

A complete, standalone Lean 4 (`v4.36.0`, `Init`-only) resolution of **Problem 3.7** (A. A. Borisov) from *The Lyapin's notebook: a collection of unsolved problems in Semigroup Theory* (edited by S. Bershadsky, S. Kublanovsky, G. Mashevitzky, `arXiv:2604.04763`, April 2026):

> **Problem 3.7** (A. A. Borisov): Describe finitely generated commutative separative $E$-semigroups.

Here a commutative semigroup $(S, +)$ is **separative** if $x + x = x + y = y + y \implies x = y$, and is an **$E$-semigroup** if $`(S, +) \cong \mathrm{End}_{\mathrm{pw}}(S)`$ under pointwise addition $(f + g)(x) = f(x) + g(x)$.

## Main Classification Theorem (`Lyapin3_7.classification_fg_comm_separative_E_semigroups`)

A finitely generated commutative separative semigroup $(S, +)$ is an $E$-semigroup **if and only if** $S$ is isomorphic to one of **seven explicit families**:

1. `ZMod n hn`: finite cyclic groups $\mathbb{Z}/n\mathbb{Z}$ ($n \ge 1$).
2. `IntSG`: the infinite cyclic group $\mathbb{Z}$.
3. `PosNat`: the positive integers $`(\mathbb{N}_{>0}, +)`$.
4. `NatSG`: the nonnegative integers $(\mathbb{N}, +)$.
5. `SubringSG n hn A`: $`S(n, A) = (\mathbb{Z}/n\mathbb{Z} \times \{z\}) \sqcup A`$ ($n \ge 1$), where $`A \subseteq (\mathbb{Z}/n\mathbb{Z}) \times \mathbb{N}_{>0}`$ (`PosSubsemiring n hn`) is **any** subset containing $(1 \bmod n, 1)$ and closed under coordinatewise addition and multiplication. Every such $S(n, A)$ is automatically finitely generated, separative, and an $E$-semigroup — strictly generalizing congruence subsemirings $`S_{n, d}`$ (the smallest genuinely new example is $`T_4 = (\mathbb{Z}/4\mathbb{Z} \times \{z\}) \sqcup \{(1, 1)\} \sqcup \{(b, m) : m \ge 2,\; b \equiv m \pmod 2\} \subsetneq S_{4, 2}`$).
6. `SInf`: $`S_\infty = (\mathbb{Z} \times \{z\}) \sqcup \{(m, m) : m \in \mathbb{N}_{>0}\}`$.
7. `T3`: $`T_3 = (\{0 < 1\} \times \mathbb{N}) \setminus \{(1, 0)\}`$ with coordinatewise $\min$ on $\{0 < 1\}$ and addition on $\mathbb{N}$.

## Repository Contents

| File | Description |
|---|---|
| `LyapinProblem3_7.lean` | Standalone Lean 4 (`v4.36.0`, `Init`-only, 9,360 lines) formalizing Hopfian property, $E$-semiring lifting, Fourier–Motzkin/Farkas over $\mathbb{Z}$, cyclic abelian $E$-rings, 5-way archimedean split, and `classification_fg_comm_separative_E_semigroups` |
| `verify_all.py` | Independent Python 3 (stdlib-only) verification of all 7 families, standard $`S_{n, d}`$, new strict subsemirings $`T_4, T_6`$, symbolic endomorphism uniqueness, and small non-examples |
| `REPORT.md` | Complete mathematical exposition, literature audit through December 2026, and Lean 4 formalization map |
| `lean-toolchain` | Pinned Lean 4 toolchain (`leanprover/lean4:v4.36.0`) |

## Verification

```bash
lean LyapinProblem3_7.lean
python3 verify_all.py
```

Both commands exit with code `0` with zero warnings and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

# Complete Resolution of Open Questions 2A and 2B from Rus–Petrușel–Șerban (2006)

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0-blue)](https://lean-lang.org/)
[![Dependencies](https://img.shields.io/badge/Dependencies-Init--only%20(zero%20external)-brightgreen)](#verification)

A complete, standalone Lean 4 (`v4.36.0`, `Init`-only) resolution of **Open question 2A** (p. 18, Bessaga converse in $K$-metric spaces) and **Open question 2B** (p. 19, Weakly Picard converse in $K$-metric spaces) from Ioan A. Rus, Adrian Petrușel, and Marcel Adrian Șerban, *"Weakly Picard operators: equivalent definitions, applications and open problems"*, *Fixed Point Theory*, Vol. 7, No. 1 (2006), pp. 3–22, Section 11.

## Main Results

Let $(Y, +, \cdot, \|\cdot\|, \le)$ be any ordered normed space over an Archimedean ordered field $R$ with a normal cone $K$ and any nonzero cone element $e \in K \setminus \{0\}$.

1. **Open Question 2A (`open_question_2A_general_Q`, `open_question_2A_resolution`):** For any nonempty set $X$, any operator $A : X \to X$ with $`F_A = F_{A^n} = \{x^{\ast}\}`$ for all $`n \in \mathbb{N}^{\ast}`$, any $\alpha \in (0, 1)$, and any linear positive operator $Q : Y \to Y$ with $Q^n \to 0$ and $\alpha e \le Q(e)$ (in particular $Q = \alpha \mathrm{Id}$`), we construct a **complete** `$K$-metric $`d_\psi`$ and Schröder pair $(A, \psi)$ via the Bessaga–Jachymski orbit-component functional $\chi : X \to R_{\ge 0}$ making $A$ a $Q$-contraction and Picard operator on $`(X, d_\psi)`$.
2. **Open Question 2B (`open_question_2B_general_S`, `open_question_2B_resolution`):** For any nonempty set $X$, any operator $A : X \to X$ with $`F_A = F_{A^n} \neq \emptyset`$ for all $`n \in \mathbb{N}^{\ast}`$, and any linear positive operator $S : Y \to Y$ with $S^n \to 0$ and $\alpha e \le S(e)$ (in particular $S = \alpha \mathrm{Id}$`), we construct a **complete** partitioned `$K$-metric $`d_\psi`$ making $A$` **cone-nonexpansive**, **globally continuous**, **orbitally continuous**, a **Weakly Picard operator**, and an orbital `$S$-contraction $`d_\psi(A^2(x), A(x)) \le S(d_\psi(A(x), x))`$.
3. **Concrete Non-Vacuity Instantiations (`open_question_2A_on_R2`, `open_question_2B_on_R2`):** Both theorems are explicitly instantiated on $`(R^2, R_+^2)`$.

## Repository Contents

| File | Description |
|---|---|
| `WeaklyPicardKMetricConverse.lean` | Standalone Lean 4 (`v4.36.0`, `Init`-only, 1,967 lines) formalization of `ArchimedeanOrderedField`, `OrderedNormedSpace`, `KMetric`, Lemmas 2.1–2.2, `bessaga_scalar_functional`, and all 6 main theorems |
| `verify_all.py` | Independent Python 3 (stdlib-only exact `Fraction` arithmetic, 397 lines) verification across scalar and non-scalar $2 \times 2$ / $3 \times 3$ positive contraction matrices and necessity boundary checks |
| `REPORT.md` | Complete mathematical exposition, 2001–Dec 2026 literature audit, and Lean 4 formalization map |
| `lean-toolchain` | Pinned Lean 4 toolchain (`leanprover/lean4:v4.36.0`) |

## Verification

```bash
lean WeaklyPicardKMetricConverse.lean
python3 verify_all.py
```

Both commands exit with code `0` with zero warnings and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

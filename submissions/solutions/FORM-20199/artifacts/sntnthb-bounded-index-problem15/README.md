# Negative Resolution of Problem 15 from Bandura & Skaskiv (2015)

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0-blue)](https://lean-lang.org/)
[![Dependencies](https://img.shields.io/badge/Dependencies-Init--only%20(zero%20external)-brightgreen)](#verification)

A complete, standalone Lean 4 (`v4.36.0`, `Init`-only) unconditional **negative resolution** of **Problem 15** from A. I. Bandura and O. B. Skaskiv, *Open problems for entire functions of bounded index in direction*, *Matematychni Studii* **43**(1), 2015, pp. 103–109 (DOI: `10.15330/ms.43.1.103-109`):

> **Problem 15.** Let $F : \mathbb{C}^{n+m} \to \mathbb{C}$ be an entire function, and let $`L_1 : \mathbb{C}^n \to \mathbb{R}_+`$ and $`L_2 : \mathbb{C}^m \to \mathbb{R}_+`$ be positive continuous functions. Suppose $F$ is of uniformly bounded $`L_1`$-index in direction $`\mathbf{b}_1 = (b_1, \dots, b_n, 0, \dots, 0)`$ and uniformly bounded $`L_2`$-index in direction $`\mathbf{b}_2 = (0, \dots, 0, b_{n+1}, \dots, b_{n+m})`$. What is a function $`L : \mathbb{C}^{n+m} \to \mathbb{R}_+`$ such that $F$ is of bounded $L$-index in direction $`\mathbf{b} = (b_1, \dots, b_{n+m})`?$

## Main Result (`Problem15.problem15_negative_resolution`)

**Answer: No such weight function $L$ exists in general.** For **every** $n, m \ge 1$ and **every** pair of nonzero directions $b^{(1)} \in \mathbb{C}^n \setminus \{0\}$, $b^{(2)} \in \mathbb{C}^m \setminus \{0\}$, using linear forms $`\xi_1(b^{(1)}) = 1`$, $`\xi_2(b^{(2)}) = 1`$, $`h(w) = \prod_{k=1}^{\infty} (1 - w / 4^{k^2})^k`$, $g(w) = \int_0^w e^{h(\zeta)}\,d\zeta$, and $E(w) = -e^{h(w) + g(w)}$, we define

$$
F(z', z'') = e^{\xi_1(z')} - e^{g(\xi_2(z''))}, \qquad L_1(z') \equiv 1, \qquad L_2(z'') = 1 + M_E(|\xi_2(z'')| + 1)\,\bigl|e^{-(h(\xi_2(z'')) + g(\xi_2(z'')))}\bigr|.
$$

Then:
1. $F$ has **uniformly bounded $`L_1`$-index $\le 1$`** in direction `$`\mathbf{b}_1 = (b^{(1)}, 0)`$;
2. $F$ has **uniformly bounded $`L_2`$-index $\le 1$`** in direction `$`\mathbf{b}_2 = (0, b^{(2)})`$ (with $`L_2 \ge 1`$ positive and continuous);
3. For **every** positive function $L : \mathbb{C}^{n+m} \to (0, \infty)$ (even without continuity), $F$ is **not** of bounded $L$-index in direction $`\mathbf{b} = (b^{(1)}, b^{(2)})`$, because at $`(g(a_M) b^{(1)}, a_M b^{(2)})`$ ($`a_M = 4^{M^2}`$) the directional slice vanishes to exact finite order $M + 1$.

## Repository Contents

| File | Description |
|---|---|
| `Problem15Resolution.lean` | Standalone Lean 4 (`v4.36.0`, `Init`-only, 8,558 lines) formalizing `Q`, Bishop–Cauchy `Real`, `C`, entire power series, Identity Theorem, Cauchy products, infinite product $h(w)$, directional derivatives, and `Problem15.problem15_negative_resolution` |
| `verify_all.py` | Independent Python 3 (stdlib-only, 236 lines) verifying sequence/tail bounds, $`|P_m(a_m)| \ge 1/2`$, coefficient domination, exact slice vanishing orders, and uniform $`L_1, L_2`$-index $\le 1$ |
| `REPORT.md` | Complete mathematical exposition, 2015–Dec 2026 literature audit, and Lean 4 formalization map |
| `lean-toolchain` | Pinned Lean 4 toolchain (`leanprover/lean4:v4.36.0`) |

## Verification

```bash
lean Problem15Resolution.lean
python3 verify_all.py
```

Both commands exit with code `0` with zero warnings and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

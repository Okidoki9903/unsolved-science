# Disproof of Problem 16 (Conjecture 4) from Bandura & Skaskiv (2015)

Standalone, first-principles **Lean 4 (`v4.36.0`, `Init`-only, zero external imports)** formalization and Python verification of the negative resolution of **Problem 16 (Conjecture 4, p. 108)** from A. I. Bandura and O. B. Skaskiv, *Open problems for entire functions of bounded index in direction*, *Matematychni Studii* **43**(1), 2015, pp. 103–109 (`FORM-20199`, DOI: `10.15330/ms.43.1.103-109`).

## Problem Statement (p. 108)

> **Problem 16.** Prove or disprove Conjecture 4: if $`l : \mathbb{C} \to \mathbb{R}_+`$ is continuous, an entire function $F$ on $`\mathbb{C}^n`$ ($n \ge 2$) has bounded $`l_j`$-index in each direction $`\mathbf{e}_j`$ ($`1 \le j \le n - 1`$), and for every fixed $`(z_1, \dots, z_{n-1}) \in \mathbb{C}^{n-1}`$ the slice $`z_n \mapsto F(z_1, \dots, z_n)`$ has bounded $`l_n`$-index, must $F$ have bounded $`l_n`$-index in direction $`\mathbf{e}_n`$?

## Main Result

**Answer: NO — Conjecture 4 is FALSE in every dimension $n \ge 2$**, even for the constant weight $l \equiv 1$ (`BanduraSkaskiv2015P16.problem16_conjecture4_disproved`).

### Explicit Counterexample in $`\mathbb{C}^n`$ ($n \ge 2$)
$$
F(z_1, \dots, z_n) = e^{z_1}\,\psi(z_n) + h(z_n),
$$
where $`\psi(z) = e^z - e^{-z} + i e^{iz} - i e^{-iz}`$ ($`\psi^{(4)} = \psi`$) and $`h(z) = \frac{1}{25} \prod_{k=1}^{\infty} (1 - z/16^k)^k`$:
1. **Entirety (`F16_isEntire`):** $F$ is entire on $`\mathbb{C}^n`$ with positive continuous weight $l \equiv 1$ (`lconst_continuousPos`).
2. **Bounded $1$-index along $`\mathbf{e}_1, \dots, \mathbf{e}_{n-1}`$ (`F16_bounded_ej`):** $F$ has bounded $1$-index $\le 1$ in every direction $`\mathbf{e}_j`$ ($`1 \le j \le n - 1`$).
3. **Bounded $1$-index on every $`z_n`$-slice (`F16_slice_bounded_en`):** For every fixed $`(z_1, \dots, z_{n-1}) \in \mathbb{C}^{n-1}`$, $`z_n \mapsto c\,\psi(z_n) + h(z_n)`$ ($`c = e^{z_1} \neq 0`$) has bounded $1$-index as a 1-variable entire function (proved via exterior domination plus 2D nested square bisection and the entire power-series identity theorem).
4. **Unbounded $1$-index along $`\mathbf{e}_n`$ (`F16_unbounded_en`):** For any putative index bound $`m_0`$, setting $`d = m_0 + 1`$, $`z_n = 16^d`$ (a zero of $h$ of exact multiplicity $d$), and $`z_1 = -(N+1)`$ sufficiently negative violates the bounded-index inequality.

## Repository Contents

- `BanduraSkaskiv2015Problem16.lean` — Complete standalone Lean 4 (`v4.36.0`, `Init`-only, 9,241 lines) formalization from rational Cauchy reals and complex power series through `problem16_conjecture4_disproved`; standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- `verify_all.py` — Portable stdlib-only Python verifier checking mathematical identities, static hygiene, and Lean 4 compilation.
- `REPORT.md` — Full mathematical exposition, literature audit, proof, and Lean 4 theorem map.

## Verification

```bash
elan run leanprover/lean4:v4.36.0 lean BanduraSkaskiv2015Problem16.lean
python verify_all.py
```

Both commands exit `0` with zero warnings, zero external imports, and standard axioms only.

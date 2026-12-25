# Disproof of Problem 11 (Conjecture 3) from Bandura & Skaskiv (2015)

Standalone, first-principles **Lean 4 (`v4.36.0`, `Init`-only, zero external imports)** formalization and Python verification of the negative resolution of **Problem 11 (Conjecture 3)** from A. I. Bandura and O. B. Skaskiv, *Open problems for entire functions of bounded index in direction*, *Matematychni Studii* **43**(1), 2015, pp. 103–109 (`FORM-20199`, DOI: `10.15330/ms.43.1.103-109`).

## Problem Statement (Verbatim, p. 107)

> **Problem 11 ([1]).** Is Conjecture 3 true?
>
> **Conjecture 3.** Let $`\{\mathbf{b}_1, \ldots, \mathbf{b}_n\}`$ be a basis in $`\mathbb{C}^n`$ and let $F(z)$, $`z \in \mathbb{C}^n`$, be an entire function of bounded $L$-index in every direction $`\mathbf{b}_i \in \mathbb{C}^n`$, $`L \in Q^n_{\mathbf{b}_i}`$, $`i \in \{1, 2, \ldots, n\}`$. Then the function $F(z)$ is of bounded $L$-index in any direction $`\mathbf{b} = \lambda_1 \mathbf{b}_1 + \ldots + \lambda_n \mathbf{b}_n`$, where $`\lambda_i \in \mathbb{C}`$ (at least one $`\lambda_i \neq 0`$).

## Main Result

**Answer: NO — Conjecture 3 is FALSE** (already in $`\mathbb{C}^2`$ with the standard basis $`\mathbf{e}_1 = (1, 0)`$, $`\mathbf{e}_2 = (0, 1)`$ and constant weight $L \equiv 1$).

We construct the explicit entire function $`F : \mathbb{C}^2 \to \mathbb{C}`$ given by
$$
F(z_1, z_2) = \phi(z_1) + h(z_1) - \phi(z_2),
$$
where
$$
\phi(z) = e^z + e^{-z} + e^{iz} + e^{-iz}, \qquad
h(z) = \frac{1}{25} \prod_{k=1}^{\infty} \left(1 - \frac{z}{16^k}\right)^k,
$$
and prove from first principles:
1. **$F$ is entire** (`BanduraSkaskiv2015P11.Fcounter_isEntire`): power series converges everywhere on $`\mathbb{C}^2`$ with $`|a_n| \le \frac{1}{25}\frac{(1/7)^n}{n!}`$.
2. **Bounded $1$-index $\le 4$ along $`\mathbf{e}_1 = (1, 0)`$** (`BanduraSkaskiv2015P11.Fcounter_bounded_e1`).
3. **Bounded $1$-index $\le 4$ along $`\mathbf{e}_2 = (0, 1)`$** (`BanduraSkaskiv2015P11.Fcounter_bounded_e2`).
4. **Unbounded $1$-index along $`\mathbf{b} = (1, 1) = \mathbf{e}_1 + \mathbf{e}_2`$** (`BanduraSkaskiv2015P11.Fcounter_unbounded_diag`): on the diagonal, $F(t, t) = h(t)$ has a zero of exact multiplicity $d$ at $`t = 16^d`$ for every $d \ge 1$, so no finite index bound $`m_0`$ exists.
5. **Combined disproof** (`BanduraSkaskiv2015P11.problem11_conjecture3_disproved`).

## Repository Contents

- `BanduraSkaskiv2015Problem11.lean` — Complete standalone Lean 4 (`v4.36.0`, `Init`-only, 7,510 lines) formalization from rational Cauchy reals and complex power series through the full disproof; standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- `verify_all.py` — Portable stdlib-only Python verifier checking exact rational inequalities, $\psi$ identities/bounds, exact Taylor coefficient domination up to degree 21, bounded $1$-index $\le 4$ along $`\mathbf{e}_1, \mathbf{e}_2`$, exact zero multiplicities along $`\mathbf{b} = (1, 1)`$, and static Lean hygiene.
- `REPORT.md` — Full mathematical exposition, proof outline, and Lean 4 theorem map.

## Verification

```bash
elan run leanprover/lean4:v4.36.0 lean BanduraSkaskiv2015Problem11.lean
python verify_all.py
```

Both commands exit `0` with zero warnings, zero external imports, and standard axioms only.

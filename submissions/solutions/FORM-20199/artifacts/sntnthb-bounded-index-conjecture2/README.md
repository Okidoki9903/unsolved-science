# Disproof of Bandura & Skaskiv (2015) Problem 7 (Conjecture 2) and Affirmative Resolution of Skaskiv (2018) Problem 6

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0-blue)](https://lean-lang.org/)
[![Dependencies](https://img.shields.io/badge/Dependencies-Init--only%20(zero%20external)-brightgreen)](#verification)

A complete, standalone Lean 4 (`v4.36.0`, `Init`-only) **disproof** of **Problem 7 (Conjecture 2)** from A. I. Bandura and O. B. Skaskiv, *Open problems for entire functions of bounded index in direction*, *Matematychni Studii* **43**(1), 2015, pp. 103–109 (DOI: `10.15330/ms.43.1.103-109`), together with a simultaneous **affirmative resolution** of **Skaskiv (2018) Problem 6** (*Mat. Stud.* **49**(1), p. 111 = Bandura & Skaskiv, *Ukr. Math. J.* **69**(3), 2017, Problem 3).

## Main Results

Consider the theta-type entire function $\Phi$ and its quotient $F(z) = \Phi(z)/z$:

$$
\Phi(z) = \sum_{m=0}^{\infty} (-1)^m e^{-3m(m+1)} \left(e^{-mz} - e^{(m+1)z}\right), \qquad F(z) = \frac{\Phi(z)}{z}, \qquad F_d(z_0, \dots, z_{d-1}) = F(z_0),
$$

with unit direction $`\mathbf{b} = e_0`$, constant weight $`L \equiv 1 \in Q_{e_0}^d`$, and radius $r = 5$:

1. **Disproof of Bandura & Skaskiv (2015) Problem 7 / Conjecture 2 (`BanduraSkaskivDisproof.disproof_bandura_skaskiv_2015_conjecture_2`):** For every dimension $d \ge 1$:
   - By the Jacobi Triple Product (proved algebraically from the $q$-binomial theorem), the exact zero set of $F$ is the punctured lattice $`Z(F) = \{6n + 2\pi i k : (n, k) \in \mathbb{Z}^2 \setminus \{(0, 0)\}\}`$, and every zero is simple.
   - $`0 \notin G_5(F)`$ (so $`\mathbb{C}^d \setminus G_5(F_d) \neq \emptyset`$) and $`\mathbb{C} \setminus G_5(F) \subseteq \{|z| \le 10\}`$.
   - The directional logarithmic derivative is uniformly bounded on $`\mathbb{C}^d \setminus G_5(F_d)`$: $`|\partial_{\mathbf{b}} F_d(z)| \le P L(z) |F_d(z)|`$.
   - Every closed disc $|t| \le 5 / L(z)$ contains at most $4$ zeros (all simple) of $`t \mapsto F_d(z + t\mathbf{b})`$.
   - Yet $`F_d`$` is **not** of bounded `$1$-index in direction $`e_0`$ (proved via an $`L^2`$-Gronwall exponential-type bound for bounded-index functions vs. super-exponential growth $`|F(3 + 6k)| \ge 18\, e^{3k^2+6k} / (3 + 6k)`$).
2. **Affirmative Resolution of Skaskiv (2018) Problem 6 (`BanduraSkaskivDisproof.affirmative_skaskiv_2018_problem_6`):** For every $`r_2 \in (0, 3)`$, every closed disc of radius $`r_2`$ contains at most $1$ zero of $F$, while $`3 + 6k \notin G_{r_2}(F)`$ for all $k \in \mathbb{N}$ with $`F'(3+6k)/F(3+6k) = k + 1 - 1/(3+6k) \to \infty`$, proving that the auxiliary small-radius coupling condition in Bandura–Skaskiv (2017) is essential.

## Repository Contents

| File | Description |
|---|---|
| `Conjecture2Disproof.lean` | Standalone Lean 4 (`v4.36.0`, `Init`-only, 10,413 lines) constructing $\mathbb{Q}$, Cauchy $\mathbb{R}$, $\mathbb{C}$, `rexp`/`rcos`/`rsin`/`rpi`, $L^2$-Gronwall exponential-type bound, $q$-binomial theorem / Jacobi Triple Product, and both main theorems |
| `verify_all.py` | Independent Python 3 (stdlib-only) verification of functional equations, Jacobi Triple Product to $< 10^{-13}$, zero lattice, exceptional set $`G_5(F)`$, log-derivative bound, super-exponential growth, and Skaskiv (2018) Problem 6 |
| `REPORT.md` | Complete mathematical exposition, 2015–2026 literature audit, and Lean 4 formalization map |
| `lean-toolchain` | Pinned Lean 4 toolchain (`leanprover/lean4:v4.36.0`) |

## Verification

```bash
lean Conjecture2Disproof.lean
python3 verify_all.py
```

Both commands exit with code `0` with zero warnings and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

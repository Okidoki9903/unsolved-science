# Disproof of Zelmanov (2007) Problem 6 in Characteristic 2 (Proof of Petrogradsky 2024 Conjecture 6(2))

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0-blue)](https://lean-lang.org/)
[![Dependencies](https://img.shields.io/badge/Dependencies-Init--only%20(zero%20external)-brightgreen)](#verification)

A complete, standalone Lean 4 (`v4.36.0`, `Init`-only) unconditional **disproof** of **Problem 6** from Efim Zelmanov, *Some open problems in the theory of infinite dimensional algebras*, *Journal of the Korean Mathematical Society* **44**(5), 2007, pp. 1185–1195 (DOI: `10.4134/JKMS.2007.44.5.1185`) in the canonical characteristic-$2$ Fibonacci case — equivalently, an unconditional **proof** of **Conjecture 6(2)** from Victor Petrogradsky, *Fibonacci Lie algebra revisited*, `arXiv:2410.08832` (October 2024), Section 8.3.

## Main Result

Let $K$ be **any** commutative ring with $1 \ne 0$ and $1 + 1 = 0$ (in particular, any field of characteristic $2$), let $`T = K[t_0, t_1, \dots \mid t_i^2 = 0]`$, let

$$
v_1 = \partial_1 + t_0 \partial_2 + t_0 t_1 \partial_3 + \dots, \qquad v_2 = \partial_2 + t_1 \partial_3 + t_1 t_2 \partial_4 + \dots,
$$

and let $`A = \operatorname{Assoc}\langle v_1, v_2 \rangle \subseteq \operatorname{End}_K(T)`$ be the associative hull of Petrogradsky's Fibonacci Lie algebra (known to be graded-nil by Petrogradsky–Shestakov–Zelmanov 2010).

Consider the explicit non-homogeneous element $`x = (v_1 v_2)^2 + v_2^2 \in A`$ and the $K$-linear projection $`\operatorname{coeff}_0 : T \to T^{(1)}`$ ($`t_0 = 0`$). Defining the Fibonacci sequence $`F_0 = F_1 = 1`$, $`F_{n+2} = F_{n+1} + F_n`$, we prove via a closed 17-rule 3-shift-invariant Fibonacci induction (`IndProp K k` for $`A_k = X^{F_{3k}}`$ and $`B_k = X^{F_{3k+1}}`$):

$$
\operatorname{coeff}_0\bigl(x^{F_{3k}}(t_{3k+4})\bigr) = t_{3k+1} \ne 0 \qquad (\forall k \ge 1).
$$

Since $`F_{3k} \ge k`$, we have $x^n \ne 0$ for every $n \in \mathbb{N}$ (`zelmanov_problem6_char2_not_nil`), so $A$ is **not** a nil algebra (`zelmanov_problem6_char2_disproved`). (Non-critical odd primes $p \ge 5$ with $p \ne m^2 + m + 1$ remain open.)

## Repository Contents

| File | Description |
|---|---|
| `ZelmanovProblem6.lean` | Standalone Lean 4 (`v4.36.0`, `Init`-only, 4,029 lines) formalization of `TruncPoly`, `LinEnd`, `InAssocSubalg`, `IndProp`, `indProp_base`, `indProp_step`, `XOpPow_fib_var`, `zelmanov_problem6_char2_not_nil`, and `zelmanov_problem6_char2_disproved` |
| `verify_all.py` | Independent Python 3 (stdlib-only, 630 lines) verification of Leibniz rules, direct powers up to $`F_9 = 55`$, all 17 base-case rules, all 17 inductive-step rules, and Fibonacci identities |
| `REPORT.md` | Complete mathematical exposition, 2007–2026 literature audit, and Lean 4 formalization map |
| `lean-toolchain` | Pinned Lean 4 toolchain (`leanprover/lean4:v4.36.0`) |

## Verification

```bash
lean ZelmanovProblem6.lean
python3 verify_all.py
```

Both commands exit with code `0` with zero warnings and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

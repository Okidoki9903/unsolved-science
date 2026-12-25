# Denominators and Parity of Higher-Dimensional Dedekind Sums over Multiplicative Subgroups (Lean 4)

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0-blue)](https://lean-lang.org/)
[![Zero Dependencies](https://img.shields.io/badge/dependencies-Init%20only-brightgreen)](#verification-commands)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

## Problem Resolved

In **Stéphane R. Louboutin**, *"On the denominator of Dedekind sums"*, *Bull. Korean Math. Soc.* **56** (2019), No. 4, pp. 815–827 (DOI: `10.4134/BKMS.b180043`; HAL deposit `hal-02111805`, submitted April 26, 2019), Louboutin proved denominator cancellation and exact parity theorems for sums of classical Dedekind sums $S(H, d) = \sum_{h \in H} s(h, d)$ over subgroups $H \le (\mathbb{Z}/d\mathbb{Z})^*$, and posed the open problem (Section 1, p. 816):

> *"It would be worth to obtain similar results for the higher dimensional Dedekind sums introduced in [11]."*
> ([11] D. Zagier, *Higher dimensional Dedekind sums*, Math. Ann. 202 (1973), 149–172.)

This repository contains a complete, elementary resolution of this open problem for **all even dimensions** $2m \ge 2$, **all moduli** $d \ge 2$ (both prime and composite, odd and even), and **all subgroups** $H \le (\mathbb{Z}/d\mathbb{Z})^*$, together with a pure standalone Lean 4 formalization and an independent Python verification suite.

## Main Results (Formally Verified in Lean 4)

For even dimension $2m \ge 2$, modulus $d \ge 2$, and Zagier's higher-dimensional Dedekind sum
$$d(d; a_1, \dots, a_{2m}) = (-1)^m \sum_{k=1}^{d-1} \prod_{j=1}^{2m} \cot\left(\frac{\pi k a_j}{d}\right),$$
set $s_{2m}(d; a_1, \dots, a_{2m}) := \frac{1}{4^m d} d(d; a_1, \dots, a_{2m})$ (so $s_2(d; 1, c) = -s(c, d)$) and define the full subgroup sum
$$S_{2m}^{\mathrm{full}}(H, d) := \sum_{h_2, \dots, h_{2m} \in H} s_{2m}(d; 1, h_2, \dots, h_{2m}) = \frac{I_{2m}^{\mathrm{full}}(H, d)}{(2d)^{2m}}.$$

1. **Prime-Modulus Exact Denominator & Parity (`prime_denominator_and_parity`):** For every odd prime $p \ge 3$, every $m \ge 1$, and every subgroup $H \le (\mathbb{Z}/p\mathbb{Z})^*$ of odd order $n > 1$,
   $$2^{2m-1} S_{2m}^{\mathrm{full}}(H, p) = \frac{1}{2p} \sum_{h_2, \dots, h_{2m} \in H} d(p; 1, h_2, \dots, h_{2m}) \in \mathbb{Z}$$
   and
   $$2^{2m-1} S_{2m}^{\mathrm{full}}(H, p) \equiv \frac{p - 1}{2} \pmod{2}.$$
   For $m = 1$, this recovers Louboutin's Theorem 6 ($2 S(H, p) \in \mathbb{Z}$ of parity $(p-1)/2$) by a completely elementary proof requiring neither cyclotomic rings $\mathbb{Z}[\zeta_p]$ nor $p > 3$. Moreover, for $m \ge 2$, not only does $p$ cancel completely, **all odd prime factors of Zagier's universal denominator $\mu_{2m}$ cancel completely as well**.
2. **Exact Sharpness (`prime_denominator_exact_3mod4`):** Whenever $p \equiv 3 \pmod{4}$, $2^{2m-1} S_{2m}^{\mathrm{full}}(H, p)$ is odd, so the reduced denominator of $S_{2m}^{\mathrm{full}}(H, p)$ is **exactly** $2^{2m-1}$.
3. **Unified Odd Composite-Modulus Theorem (`odd_denominator_and_parity`):** For every odd $d \ge 3$, every $m \ge 1$, and every subgroup $H \le (\mathbb{Z}/d\mathbb{Z})^*$ of odd order $n$, with $T(H, d) = \sum_{h \in H} h$ and $g = \gcd(d, T(H, d))$,
   $$M := 2^{2m-1} \gcd(g, n) \left(\frac{d}{g}\right)^{2m} S_{2m}^{\mathrm{full}}(H, d) \in \mathbb{Z} \qquad \text{and} \qquad M \equiv \frac{d - 1}{2} \pmod{2}.$$
4. **General Composite-Modulus Theorem (`composite_denominator_bound`):** For every $d \ge 2$ (odd or even), every $m \ge 1$, and every subgroup $H \le (\mathbb{Z}/d\mathbb{Z})^*$ of order $n$, with $g' = \gcd(d, 2 T(H, d))$,
   $$2^{2m} \gcd(g', n) \left(\frac{d}{g'}\right)^{2m} S_{2m}^{\mathrm{full}}(H, d) \in \mathbb{Z}.$$
5. **Vanishing Theorem (`neg_one_mem_vanishes`):** If $-1 \in H$, then $S_{2m}^{\mathrm{full}}(H, d) = 0$ for all $m \ge 1$.

## Files

- `HigherDimDedekindSubgroup.lean` — Pure standalone Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero incomplete proofs, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- `verify_all.py` — Independent Python 3 stdlib-only verification script.
- `REPORT.md` — Full mathematical report, source/literature audit, proof exposition, and verification log.

## Verification Commands

```bash
# Lean 4 verification (v4.36.0, Init-only):
elan run leanprover/lean4:v4.36.0 lean HigherDimDedekindSubgroup.lean

# Independent Python verification (stdlib-only):
python3 verify_all.py
```

# Negative Resolution of Goebel's Questions 5 & 6 (`FORM-20500`): Nonexistence of Maximally Rotund 2D Banach Spaces for Every $a \in (0, 2)$

This repository contains a complete, machine-verified negative resolution of **Kazimierz Goebel's Questions 5 & 6** (plus sharp asymptotic slope progress on **Question 4**) from:

> T. Bermúdez, M. González, and J. Pello, *"Several Open Problems in Operator Theory"*, *Extracta Mathematicae* **28**(2) (2013), pp. 149–156, Section 2 (*Rotundity of balls in two-dimensional Banach spaces*).

**Scope & Disjointness:** Strictly disjoint from PR `#4885` (Robin Harte Questions 7 & 8 and Vladimír Müller Question 11).

---

## Main Results (For Every $a \in (0, 2)$)

Let $\mathcal{E}\sb a$ be the class of all two-dimensional real Banach spaces $E$ with characteristic of convexity $\varepsilon\sb 0(E) = a$.

1. **Complete Negative Resolution of Question 5 (`goebel_question_5_negative`):** For every $a \in (0, 2)$, there does **not** exist any space $E\sb a \in \mathcal{E}\sb a$ such that $\delta\sb E(\varepsilon) \le \delta\sb {E\sb a}(\varepsilon)$ for all $E \in \mathcal{E}\sb a$ and all $\varepsilon \in [a, 2)$.
2. **Complete Resolution of Question 6 (`goebel_question_6_no_extremal`):** For every $a \in (0, 2)$ and every $E\sb a \in \mathcal{E}\sb a$, there exist $E \in \mathcal{E}\sb a$ and $\varepsilon \in [a, 2)$ such that $\delta\sb {E\sb a}(\varepsilon) < \delta\sb E(\varepsilon)$.
3. **Sharp Asymptotic Slope for Question 4 (`goebel_question_4_asymptotic_slope`):**
   - Globally, $\delta\sb E(\varepsilon) \le \frac{\varepsilon - a}{2 - a}$ for all $E \in \mathcal{E}\sb a$ and $\varepsilon \in [a, 2]$;
   - Every individual $E \in \mathcal{E}\sb a$ has right-derivative strictly less than $\frac{1}{2 - a}$ at $\varepsilon = a^+$ (`TheoremA.strict_slope_gap`);
   - For every $c < \frac{1}{2 - a}$, an explicit 4-way symmetric finite polyhedral norm $E \in \mathcal{E}\sb a$ achieves $\delta\sb E(\varepsilon) \ge c(\varepsilon - a)$ on $[a, a + \eta]$ (`TheoremB.polyhedral_family_sharp_slope`).

---

## Files

| File | Description |
| --- | --- |
| [`GoebelRotundity.lean`](GoebelRotundity.lean) | Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, 5,167 lines) constructing $\mathbb{Q}$, Cauchy reals $\mathbb{R}$, 2D normed spaces, Clarkson's modulus $\delta\sb E(\varepsilon)$, Goebel's characteristic $\varepsilon\sb 0(E)$, and proving Theorems A, B, and Goebel Questions 5, 6, and 4 (asymptotic slope). |
| [`verify_all.py`](verify_all.py) | Portable Python stdlib-only verifier checking exact `Fraction` invariants and boundary sampling of Theorem B, Theorem A hexagon/shaved-ellipse witnesses, and static integrity of `GoebelRotundity.lean`. |
| [`REPORT.md`](REPORT.md) | Full technical report: verbatim problem statements, December 2026 literature audit, complete proofs, and Lean 4 theorem map. |

---

## Verification

```bash
elan run leanprover/lean4:v4.36.0 lean GoebelRotundity.lean
python verify_all.py
```

Both commands exit with code `0`, zero warnings, and `#print axioms` confirms exclusively `[propext, Classical.choice, Quot.sound]`.

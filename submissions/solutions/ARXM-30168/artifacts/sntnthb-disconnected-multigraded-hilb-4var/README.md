# Resolution of Problem XXXIV (`ARXM-30168`): 4-Variable Disconnected Multigraded Hilbert Scheme with Eventually Constant Hilbert Function

This repository contains a complete, machine-verified resolution of **Problem XXXIV (#34)** from:

> Joachim Jelisiejew, *"Open problems in deformations of Artinian algebras, Hilbert schemes and around"*, `arXiv:2307.08777v2` (2023; updated 2026), Section 5.1 (*Multigraded Hilbert schemes*).

**Scope & Disjointness:** Strictly disjoint from PR `#2631`/`#3250` (Problem XXXV), PR `#4188` (Problem XIX), and PR `#4795` (Problems XIII & XV).

---

## Verbatim Problem Statement

> **Problem XXXIV.** Give a ``small'' example of a disconnected multigraded Hilbert scheme, preferably with $H\sb r$ eventually constant.

Prior records: Santos (2005) constructed a 26-variable disconnected toric Hilbert scheme; Cid-Ruiz (`arXiv:2608.07704`, August 2026) constructed a 5-variable disconnected bigraded Hilbert scheme on $\mathbb{P}^2 \times \mathbb{P}^1$ with non-constant 1-dimensional Hilbert polynomial $4z\sb 1 + 2z\sb 2 - 2$.

---

## Main Result

In the **4-variable** polynomial ring $S = R[x, y, z, w]$ with twisted-cubic $\mathbb{N}^2$-grading

$$\deg(x) = (0, 1), \qquad \deg(y) = (1, 1), \qquad \deg(z) = (2, 1), \qquad \deg(w) = (3, 1),$$

define the **eventually constant** Hilbert function $h(a, b) = 1$ on the 12-element set

$$F = \{(0,0), (0,1), (1,1), (2,1), (3,1), (0,2), (2,2), (3,2), (4,2), (3,3), (4,3), (6,3)\}$$

and $h(a, b) = 0$ elsewhere (in particular $h(a, b) = 0$ for all $b \ge 4$, total length $12$).

Then for **every local commutative ring $R$**, the Haiman–Sturmfels multigraded Hilbert scheme $\operatorname{Hilb}\sb S^h(R)$ consists of **exactly two distinct monomial ideals**:

- $I\sb 1 = (w^2, zw, yw, xw, xz, xy, yz^2, x^3, z^4, y^3z, y^4)$,
- $I\sb 2 = (w^2, zw, yw, yz, y^2, xy, x^2z, x^3, z^4, xz^3)$.

In particular, for every field $\Bbbk$, both $\operatorname{Hilb}\sb S^h(\Bbbk) = \{I\sb 1, I\sb 2\}$ and $\operatorname{Hilb}\sb S^h(\Bbbk[\varepsilon]/(\varepsilon^2)) = \{I\sb 1, I\sb 2\}$ (vanishing Zariski tangent spaces), giving an exact scheme isomorphism over $\mathbb{Z}$:

$$\operatorname{Hilb}\sb S^h \cong \operatorname{Spec}(\mathbb{Z}) \sqcup \operatorname{Spec}(\mathbb{Z}).$$

---

## Files

| File | Description |
| --- | --- |
| [`ProblemXXXIV.lean`](ProblemXXXIV.lean) | Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, 1,539 lines) proving `h_eventually_constant`, `hilb_local_classification`, `hilb_field_two_points`, and `hilb_dual_numbers_trivial`. |
| [`verify_all.py`](verify_all.py) | Portable Python stdlib-only verifier checking order ideals, minimal generators, exact $\mathbb{Q}$-rank of Zariski tangent spaces, and exhaustive enumeration over $(\mathbb{P}^1(\mathbb{F}\sb p))^3$ for $p \in \{2, 3, 5, 7\}$. |
| [`REPORT.md`](REPORT.md) | Full technical report: verbatim problem statement, December 2026 literature audit, complete case analysis, and verification record. |

---

## Verification

```bash
elan run leanprover/lean4:v4.36.0 lean ProblemXXXIV.lean
python verify_all.py
```

Both commands exit with code `0`, zero warnings, and `#print axioms` confirms exclusively standard Lean 4 axioms (`[propext, Classical.choice, Quot.sound]`).

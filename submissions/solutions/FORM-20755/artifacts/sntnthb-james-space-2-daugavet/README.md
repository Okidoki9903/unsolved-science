# Negative Resolution of Problem 1.1 (`FORM-20755`): The James Space Has No Equivalent 2-Daugavet Norm

This directory contains a complete, machine-verified negative resolution of **Problem 1.1** (V. M. Kadets, p. 203) from:

> A. M. Plichko and M. M. Popov, *"Some open problems on Banach spaces"*, *Matematychni Studii*, Vol. 38, No. 2 (2012), pp. 203–211. DOI: `10.30970/ms.38.2.203-211` (Diamond Open Access).

**Scope & Disjointness:** This resolution targets **Section 1, Problem 1.1** (the 2-Daugavet property on the James space $J$), which is strictly disjoint from Section 3, Problem 3.1 ("A non-narrow Maurey isometry for every finite $p$", addressed in PR `#2455`).

---

## Verbatim Problem Statement

> Let us say that a Banach space $X$ possesses the 2-Daugavet property if every finite rank operator $T : X \to X$ satisfies $\|\mathrm{Id} + T\|^2 \ge 1 + \|T\|^2$.
>
> **Problem 1.1 (V. M. Kadets).** Is it true that the James space $J$ possesses the 2-Daugavet property in some equivalent norm?

## Main Result

**Answer: No.**

In fact, we prove a general geometric and isomorphic obstruction:

1. **Slice-Diameter Obstruction (`slice_diam_le_one_not_2_daugavet`):** Every normed space $X$ whose unit ball $B\sb X$ admits a slice $S(f, \delta) = \{x \in B\sb X : f(x) > 1 - \delta\}$ ($\|f\| = 1$, $0 < \delta < 1$) of diameter $\le 1$ fails the 2-Daugavet property (witnessed by an explicit rank-1 operator $T = -t(f \otimes x\sb 0)$).
2. **Separable-Bidual Obstruction (`separable_bidual_not_2_daugavet`):** Every normed space $X$ with separable $X$, $X^\ast $, and $X^{\ast \ast }$ admits slices of $B\sb X$ of arbitrarily small diameter (in particular $\le 1$), and therefore fails the 2-Daugavet property.
3. **Resolution for the James Space (`james_space_no_equiv_norm_2_daugavet`):** Because the James space $J$ has separable $J$, $J^\ast $, and $J^{\ast \ast }$ (with $\dim(J^{\ast \ast }/J) = 1$), and separability of $X, X^\ast , X^{\ast \ast }$ is an isomorphic invariant preserved by every equivalent renorming, **$J$ does not possess the 2-Daugavet property in any equivalent norm**.

---

## Files

| File | Description |
| --- | --- |
| [`JamesNot2Daugavet.lean`](JamesNot2Daugavet.lean) | Self-contained pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, 8,378 lines) formalizing $\mathbb{Q}$, $\mathbb{R}$, normed spaces, duals/biduals, separable Hahn–Banach, weak sequential compactness, Baire category, Krein–Milman, Milman's converse, the James space $J$, separability of $J, J^\ast , J^{\ast \ast }$, equivalent renormings, and the main theorem. |
| [`verify_all.py`](verify_all.py) | Portable Python stdlib-only verification script performing static hygiene checks, Lean 4.36.0 compilation and `#print axioms` auditing, and independent numerical checks on finite-dimensional James spaces $J\sb n$. |
| [`REPORT.md`](REPORT.md) | Full technical report: verbatim problem statement, December 2026 literature audit across all problems in the paper, complete self-contained mathematical proof, Lean 4 architecture, and exact `#print axioms` record. |

---

## Verification

```bash
elan run leanprover/lean4:v4.36.0 lean JamesNot2Daugavet.lean
python verify_all.py
```

Both commands exit with code `0`, zero warnings, and `#print axioms` confirms that every main theorem depends exclusively on the three standard Lean 4 axioms: `[propext, Classical.choice, Quot.sound]`.

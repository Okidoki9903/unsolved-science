# FORM-20156: Disproof of Conjecture 8.6 in Pesin & Climenhaga (2010)

## Source Reference

- **Paper:** Yakov Pesin and Vaughn Climenhaga, *Open problems in the theory of non-uniform hyperbolicity*, Discrete and Continuous Dynamical Systems **27**(2) (2010), 589–607.
- **DOI:** `10.3934/dcds.2010.27.589`
- **Author Preprint:** `https://yakovpesin.com/surveys/open-problems.pdf`
- **Catalog ID:** `FORM-20156` (multi-problem survey containing 10 numbered conjectures/problems)

## Resolution Summary (`SOLVED_PART`)

We **disprove Conjecture 8.6** (p. 20 of the paper) in full generality: conditions (1) and (2) of Conjecture 8.6 are mutually contradictory for **every** $C^1$ diffeomorphism $f : M \to M$ of a compact Riemannian manifold $M$ and **every** nonempty trapping region $U$ ($\overline{f(U)} \subset U$). Specifically, if the topological attractor $\Lambda = \bigcap\sb {n \ge 0} f^n(U)$ is uniformly partially hyperbolic (with either $\dim E^u \ge 1$ or $\dim E^s \ge 1$), then **every** point $x \in U$ — not merely points on $\Lambda$ — possesses a nonzero tangent vector $v \in T\sb x M$ with $\chi^+(x, v) \ne 0$ (strictly positive if $\dim E^u \ge 1$, strictly negative if $\dim E^s \ge 1$).

The other 9 open problems/conjectures in the survey (Conjectures 4.2, 4.4, 7.1, 7.3; Problems 4.6, 4.7, 5.2, 7.2, 8.5) remain open and are documented in [`REPORT.md`](REPORT.md).

## Files

- [`DisproofConjecture86.lean`](DisproofConjecture86.lean): Pure standalone Lean 4 (`v4.36.0`, `Init`-only, 2,300 lines, zero external imports, zero custom axioms) formalizing both the unstable-bundle disproof (`disproof_conjecture_8_6_unstable`) and the dual stable-bundle disproof (`disproof_conjecture_8_6_stable`), along with first-principles proofs of compactness/trapping-region convergence (`trapping_enters_neighborhood`), cone-field invariance/expansion/contraction, and Bernoulli-inequality Lyapunov-exponent bounds.
- [`verify_all.py`](verify_all.py): Portable Python 3 stdlib-only verification script checking exact rational bounds, concrete trapping-region dynamics, static Lean source hygiene, and Lean 4.36.0 compilation + `#print axioms`.
- [`REPORT.md`](REPORT.md): Complete mathematical report, verbatim problem statement, December 2026 literature audit of all 10 problems in the paper, complete proof, and `#print axioms` verification record.

## Quick Verification

```bash
elan run leanprover/lean4:v4.36.0 lean DisproofConjecture86.lean
python verify_all.py
```

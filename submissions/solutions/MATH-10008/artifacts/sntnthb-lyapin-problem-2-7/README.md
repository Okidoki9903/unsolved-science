# Resolution of Lyapin's Notebook Problem 2.7 (E. S. Lyapin)

Standalone, first-principles **Lean 4 (`v4.36.0`, `Init`-only, zero external imports)** formalization and Python verification of the complete resolution of **Problem 2.7** (posed by **E. S. Lyapin**) from *The Lyapin's Notebook: a collection of unsolved problems in Semigroup Theory* (`arXiv:2604.04763`, April 2026, Section 2; continuation of *The Sverdlovsk Notebook*, `MATH-10008`).

## Problem Statement (Verbatim, Section 2)

> **Problem 2.7 (E. S. Lyapin).** Under what conditions is a system of identical inequalities (identical relations of precedence) equivalent to a system of identities? This problem is solved for systems consisting of a single identical inequality in [Mak1].

## Main Results

1. **Bloom Completeness (`LyapinProblem2_7.bloom_completeness`):** For any system $`P \subseteq X^+ \times X^+`$ of identical inequalities and any words $s, t \in X^+$, $`P \models (s \le t) \iff s \to_P^* t`$.
2. **Complete Six-Way Characterization (`LyapinProblem2_7.problem_2_7_characterization`):** For any (finite or infinite) system $P$ of identical inequalities, the following six conditions are equivalent:
   - $P$ is equivalent to some system of semigroup identities (`EquivToIdentities P`),
   - $P$ is equivalent to its own equational collapse $`P^= = \{u = v : (u, v) \in P\}`$ (`EquivToCollapse P`),
   - $`\mathcal{V}(P)`$ is closed under order-duals ($`P \models P^{\mathrm{op}}`$, `ClosedUnderDual P`),
   - every $(u, v) \in P$ has a reverse derivation $`v \to_P^* u`$ (`RewriteCycle P`),
   - the derivation preorder $`\to_P^*`$ on $X^+$ is symmetric (`DeriveSymmetric P`),
   - the free ordered semigroup $`F_P`$ has the discrete order (`FreeOrderDiscrete P`).
3. **Exact Zero-Word Reduction & $\Sigma^0_1$-Completeness (`zero_word_reduction_top`, `zero_word_reduction_bot`):** For any equational system $E$ with a zero word $`w_0`$ and any word $s \in X^+$,
   - `EquivToIdentities (E ∪ E^op ∪ {s ≤ w₀}) ↔ EntailsEq E s w₀`
   - `EquivToIdentities (E ∪ E^op ∪ {w₀ ≤ s}) ↔ EntailsEq E s w₀`
   showing (via Murskii 1968 / Melnichuk 1984 / Sapir 1988) that for finite systems $P$, equivalence to a system of identities is recursively enumerable yet algorithmically undecidable.
4. **Sharp Structural Phenomena:** finite-order variable-renaming equivalence (`finite_order_renaming_equiv`), monotonicity obstructions (`monotone_increasing_not_equiv`, `monotone_decreasing_not_equiv`), collective collapse $`\{x \le x^{m+1}, x^{n+1} \le x\} \equiv \{x = x^{1 + \gcd(m, n)}\}`$ (`collective_collapse_gcd`), and the balanced asymmetric normal-form obstruction $x^2 y \le x y^2$ (`balanced_asymmetric_not_equiv`).

## Repository Contents

- `LyapinProblem2_7.lean` — Complete standalone Lean 4 (`v4.36.0`, `Init`-only, 1,298 lines) formalization through all 9 main theorems; standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- `verify_all.py` — Portable stdlib-only Python verifier checking single-inequality cycles, collective collapse, top/bottom-zero constructions, static hygiene, and Lean 4 compilation.
- `REPORT.md` — Full mathematical exposition, literature audit, proofs, and Lean 4 theorem map.

## Verification

```bash
elan run leanprover/lean4:v4.36.0 lean LyapinProblem2_7.lean
python verify_all.py
```

Both commands exit `0` with zero warnings, zero external imports, and standard axioms only.

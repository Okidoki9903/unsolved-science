# FORM-20310: Lean 4 formalization of the published answer to Open Problem 6 (PARTIAL)

**Scope: PARTIAL.** Formalized completely: **Example 9 / Open Problem 6** (finitely generated, non-periodic, topologically
mixing and transitive NADS with dense periodic points and two invariant periodic points with disjoint orbits). **Not
formalized:** Example 7 (answer to Open Problem 5), which relies on an almost equicontinuous non-minimal homeomorphism from
Akin-Auslander-Berg, and the sensitivity/Auslander-Yorke side remarks. Published result; no novelty is claimed.

## The problem and the answer
Yang and Li (J. Difference Equ. Appl. 24 (2018)) proved that a finitely generated, topologically transitive NADS on a
metric space without isolated points, with dense periodic points and two invariant periodic points with disjoint orbits,
is sensitive; Open Problem 6 asks for such a system that is "only finitely generated but not periodic". X. Wu and
G. Chen (arXiv:1910.00934, Example 9) give the shift on {0,1}^N driven by the Thue-Morse sequence over σ, σ². Credit to
Wu and Chen.

## What `Form20310.lean` proves (`import Mathlib` only; no `sorry`; `#print axioms` on `open_problem_6` and
`g_not_periodic` gave only `propext`, `Classical.choice`, `Quot.sound`; 21 lemmas/theorems, 0 examples)
- Definitions: `comp` (compositions f_{n-1}∘…∘f_0), `orbit`, `Transitive`, `Mixing`, `IsPeriodicPt`, `IsInvPeriodicPt`;
  Thue-Morse `tm` (`tm (2i) = tm i`, `tm (2i+1) = 1 - tm i`), the space `Sig = ℕ → Bool` (product topology), shifts `sh k`,
  the maps `g i = sh (1 + tm i)` (σ or σ²), `e n = Σ_{i<n} (1 + tm i)`.
- `comp_g : comp g n x = sh (e n) x`; `sum_tm_block`, `e_double : e (2M) = 3M` (every block of length 2M has M ones).
- `g_mixing`, `g_transitive`; `periodic_dense` (periodic points are dense); `not_isolated`; `g_range_finite` (only σ, σ²);
  `g_not_periodic` (the driving sequence is not periodic, via `tm_no_period`); `const_invperiodic`, `const_orbits_disjoint`.
- `open_problem_6`: all these properties together.
- Hypotheses satisfiable: the theorem itself is the explicit example (no further hypotheses).

## Reading choices
- Σ carries the product topology of {0,1}^N; the paper's metric d(x,y) = Σ|x_n − y_n|/2^n induces it (standard, not
  formalized); the properties involved (transitivity, mixing, periodicity, isolated points) are topological or
  algebraic. "Per = Σ" is read as density of periodic points (see STATEMENT.md).
- "Not periodic" is read as: the sequence of maps is not periodic, ¬∃ p > 0, ∀ i, g (i + p) = g i.
- Indexing from 0; Thue-Morse t(i) = parity of the binary digit sum of i (t 0 = 0), so g_0 = σ.
- Periodic points are produced as η_j = x_{j mod 3L}, with period n = 2L, using Σ_{i<2Lk}(1 + t_i) = 3Lk.

## Limits
Spec-audit PR #1803 (davegoldblatt) records this entry. Compiled with Lean 4.33.1 / Mathlib (not 4.36).

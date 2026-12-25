# FORM-21160: Lean 4 formalization of the published answer (WHOLE answer)

**Scope: WHOLE.** Both Theorem 2.1 and Theorem 2.2 of the paper (the answers to Hutník's Problems 9.4 and 9.5),
each with its forward implication and its counterexample, are formalized in full generality (all measurable
spaces, all capacities, all semicopulas). Nothing is left out. This is a formalization of a published result;
no novelty is claimed.

## The problem and the answer

Problem 9.4 (Mesiar-Stupňanová, FSS 261 (2015); Borzová-Molnárová-Halčinová-Hutník): characterize the capacities
for which strict convergence in measure is equivalent to convergence in measure. Problem 9.5: for which
semicopulas/capacities is strict convergence in measure equivalent to mean convergence w.r.t. the seminormed
fuzzy integral I_S? Answer (M. Boczek, M. Kaluszka, arXiv:1501.03136, Theorems 2.1 and 2.2): strict convergence
always implies convergence in measure and in mean, and the converses fail for every capacity and every
semicopula, via the constant sequence a_n → 0, f = 0. So for no capacity (resp. no pair) is there an equivalence.
All credit to Boczek and Kaluszka.

## What `Form21160.lean` proves

(`import Mathlib` only; no `sorry`; `#print axioms` on the five main theorems gave `propext`,
`Classical.choice`, `Quot.sound`. 23 lemmas/theorems and 4 `example`s.)

Definitions: `Capacity X` (monotone on measurable sets, `μ ∅ = 0`, `μ univ = 1`), `Semicopula` (monotone in each
argument on [0,1], neutral element 1), `IsUnitFn` (measurable, values in [0,1]), `sugeno S μ f`
(= sup over t ∈ [0,1] of S(t, μ{f ≥ t})), `ConvInMeasure`, `StrictConvInMeasure`, `ConvInMean`.

- `strict_imp_inMeasure`: Theorem 2.1, forward implication, for every capacity.
- `inMeasure_not_imp_strict` and `no_capacity_strict_iff_inMeasure`: Theorem 2.1, the reverse implication fails
  for every capacity `μ` (so no capacity makes the notions equivalent: the answer to Problem 9.4).
- `strict_imp_inMean`: Theorem 2.2, forward implication, for every semicopula and capacity.
- `inMean_not_imp_strict` and `no_pair_strict_iff_inMean`: Theorem 2.2, the converse fails for every
  semicopula `S` and capacity `μ` (the answer to Problem 9.5).
- Supporting lemmas: `Capacity.nonneg`, `Capacity.le_one`, `Semicopula.nonneg`, `Semicopula.le_right`,
  `Semicopula.le_left`, measurability lemmas, `sugeno_nonneg`, `sugeno_le_pos`, the sequence `a n = 1/(n+2)` with
  `a_pos`, `a_le_one`, `a_tendsto`, `const_isUnitFn`, `zero_isUnitFn`, `const_not_strict`; the lemma
  `unit_mem_of_nonneg_le_one` is unused.
- Checked instances (4 `example`s plus `diracCap`, `minSC`, `prodSC`): a concrete capacity on the one-point
  space, the minimum and product semicopulas, a strictly convergent sequence (hypothesis of Thm 2.1/2.2
  satisfiable), and the final non-equivalence statement instantiated at these.

## Reading choices

- Capacities/semicopulas are real-valued functions with the stated axioms (values in [0,1] follow); `μ` is only
  evaluated on measurable sets (the sets `{|f_n − f| ≥ t}` etc. are proved measurable).
- "On any measurable space" is read as "for the given capacity on the given space"; since the counterexample works
  for every space carrying a capacity, the non-equivalence holds on every measurable space, in particular for all.
- The proof of the forward half of Theorem 2.2 differs from the paper's (which passes through a sup/ε argument):
  Lean proves the cleaner bound I_S(µ, g) ≤ µ{g > 0}, which gives the same conclusion directly.

## Limits

The paper's problem 9.4 asks to "characterize" the capacities; the answer formalized is the paper's: the class
is empty (for every capacity the equivalence fails). Compiled with Lean 4.33.1 / Mathlib (not 4.36); short `simp`
calls appear only in `diracCap` and one `example`.

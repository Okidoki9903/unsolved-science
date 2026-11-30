# FORM-20826: Lean 4 formalization of the published answer (PARTIAL)

**Scope: PARTIAL.** Bouafia's open problem has two questions. The Ma-Zhang note answers the *second*
(finite metric spaces of negative type) by Theorem 1 with Corollary 3, and the *first* (finite subsets of R^n)
by Theorem 4 (eight points in R^4 with exp(-D/1000), certified by rational bounds). This package formalizes
the **negative-type answer completely (Theorem 1 and Corollary 3)** and does **not** formalize Theorem 4 (the
Euclidean answer), nor the note's other statements (Proposition 5 and the persistence/cardinality extensions
for every n ≥ 5). This is a formalization of a published (unrefereed) result; no novelty is claimed.

## The problem and the answer

P. Bouafia (arXiv:2605.03681v1, Section 4.1, p. 18) asked whether his algorithm DiversityMaximizingMeasure
computes the maximizing-diversity measure of all finite subsets of R^n, and of all finite metric spaces of
negative type. H. Ma and W. Zhang (Zenodo note v2, doi 10.5281/zenodo.24212421) answer both negatively;
the negative-type case by an explicit five-point example (scaled Hamming distance, similarity (19/20)^Hamming)
where the algorithm stops after two solves at p = (15961, 22820, 0, 0, 22820)/61601, but moving a little
mass to the point 3 (which had negative weight) strictly lowers the energy. Credit for the example and the
exact numbers belongs to Ma and Zhang; Bouafia posed the problem.

## What `Form20826.lean` proves (namespace `Form20826`, `import Mathlib` only)

No `sorry`; `#print axioms` on `bouafia_negative_type_answer`, `corollary3`, `principal_submatrix_posdef`,
`exp_neg_dd` gave `propext`, `Classical.choice`, `Quot.sound`. 29 lemmas/theorems and 2 `example`s.

- Data: `bv` (the five binary vectors), `Ham`, `Hm` (explicit Hamming table of the note, `Ham_eq_Hm`),
  `c = log (20/19)`, the metric `dd i j = c * Ham i j`, similarity `Zr i j = (19/20)^(Hm i j)`
  with `exp_neg_dd : exp (-(dd i j)) = Zr i j`.
- `dd_metric`: `dd` is a metric. `dd_negative_type`: `dd i j = Σ_k (f i k - f j k)^2` for
  `f i k = √c · (b_i)_k` (isometric embedding of `(X, √d)` into the Hilbert space `R^5`).
- `quad_ldl`, `quad_nonneg`, `quad_pos`: `Z` is positive definite via an explicit rational LDL decomposition;
  `principal_submatrix_posdef`: every nonempty principal submatrix is positive definite.
- `DelOut`: Bouafia's algorithm as an inductive relation (`Solves A w` = `Z_A w = 1_A`, zero outside `A`;
  stop if `w ≥ 0` and return `w / Σ w`, else restrict to `{w > 0}`); `solves_unique` (each solve is unique).
- `deletion_output : DelOut univ p ↔ p = p0` with `p0 = (15961, 22820, 0, 0, 22820)/61601`: the run is exactly
  the note's: first solve `w0` with signs (+,+,−,−,+) (`w0_solves`, `filter_w0 : {w0 > 0} = {0,1,4}`), second
  solve `w1` nonnegative (`w1_solves`, `w1_nonneg`, `w1_normalize`).
- `energy_gap : E p0 − E pp = 1707687919/246404000000000` for the competitor `pp = 0.999 p0 + 0.001 e_3`
  (both in the simplex, `simplex_p0`, `simplex_pp`) and `p0_not_divmax`.
- `bouafia_negative_type_answer`: the packaged negative answer (metric, negative type, positive definiteness,
  the algorithm's unique output is `p0`, and `p0` is not diversity-maximizing).
- `corollary3`: `pstar = (333299, 456400, 0, 44499, 456400)/1290598` is the unique minimizer of `E` on the
  simplex, `E(p*) = 9232505841/10324784000`, `pstar 3 > 0` while `w0 3 < 0`.
- Two `example`s check entries of the similarity matrix (`Z 0 1 = (19/20)^3`, `Z i i = 1`).

## Reading choices and deviations

- The note's Proposition 2 (optimality criterion) is not stated as a lemma; `corollary3` instead uses the
  identity `E(r) = E(p) + 2 (r−p)ᵀ Z p + (r−p)ᵀ Z (r−p)` (`quad_expand`), the exact vector `Z p*`, and positive
  definiteness. The tensor-product proof of positive definiteness in the note is replaced by the explicit
  LDL decomposition of the 5×5 matrix (positive definiteness of `Z` gives it for all principal submatrices).
- "Negative type" is formalized as `d(i,j) = ‖f i − f j‖²` for points of `R^5` with the Euclidean norm.
- The stopping line of Algorithm 1 is read as `w ≥ 0` (as the note states).
- `DelOut` is a relational model of the algorithm (any solution of `Z_A w = 1_A`); `solves_unique` shows the
  solution is unique, so `deletion_output` pins down the run completely.

## Limits

Theorem 4 (Euclidean, eight points in R^4) is not formalized. The source note is a Zenodo preprint (the
paper's own pinned Lean source, referred to in the note, was not consulted). Compiled with Lean 4.33.1 /
Mathlib (not 4.36); `simp only [...]`+`ring`/`norm_num` evaluate rational arithmetic on explicit tables.

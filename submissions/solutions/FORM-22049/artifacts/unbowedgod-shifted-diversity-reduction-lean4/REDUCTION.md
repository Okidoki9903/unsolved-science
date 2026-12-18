# FORM-22049: the s-diversity problem for shifted families

Source: P. Frankl, A. Kupavskii, arXiv:1806.08855v3, Problem 1. For `F ⊆ C([n],k)` with `ν(F) ≤ s`,
`γ_s(F) = min_{|T|=s} #{A ∈ F : A ∩ T = ∅}`. The problem: for `n ≥ k(s+1)` find the maximum of `γ_s` over (shifted)
families, and decide when `γ_s(F) ≤ max_{2≤i≤k} γ_s(𝒜_i)`.

## What is proved (`ShiftedDiversity.lean`)

* `reduction`: an exact equivalence, for all `n ≥ s` and `k ≥ 1`, between the problem for shifted families and the
  maximum size of a shifted `k`-uniform family on `n - s` points any `s+1` members of which (repetitions allowed)
  cover at most `(s+1)(k-1)` points.
* `endpoint`, `endpoint_inequality`: for `n = k(s+1)` and all `k, s` the maximum over shifted families is
  `C(n-s-1,k) = γ_s(𝒜_k)`; the inequality of the problem holds there for `k ≥ 2`.
* `general_fails`: for `(n,k,s) = (6,3,1)` the inequality fails for a non-shifted family (5 against 4).

## What is not proved

The range between `k(s+1)` and `n₀(k,s)`. This record is a reduction with one settled endpoint, not a solution of
the problem.

## Prior art

* Frankl and Kupavskii, "Diversity", arXiv:1811.01111: Lemma 13 (the case `s = 1` of one direction of the
  equivalence, for `r`-wise `t`-intersecting families), Lemma 29 (graphs, `k = 2`, all `n`), Theorem 28 (all
  families, `n > n₀(k,s)`).
* P. Frankl, "On Sperner families satisfying an additional condition", JCTA 1976: `cover_bound` is the dual form of
  the theorem on `r`-wise intersecting uniform families, at one value of the parameters.
* R. Ahlswede, L. Khachatrian, "The complete intersection theorem for systems of finite sets", 1997: with the
  equivalence it gives the inequality for shifted families, `s = 1`, all `n ≥ 2k` (not formalized).
* The failure for general families and `s = 1` is stated in the source, with a reference to Kupavskii.

## Exploration (not part of the proof)

An exact search (CP-SAT over shifted families) found no counterexample to the inequality for `s = 2`: `k = 3`,
`9 ≤ n ≤ 16`; `k = 4`, `12 ≤ n ≤ 16`; `k = 5`, `15 ≤ n ≤ 19`; and `s = 3`: `k = 3`, `12 ≤ n ≤ 19`; `k = 4`,
`16 ≤ n ≤ 23`. For general (non-shifted) families it found no counterexample at `(n,k,s) = (9,3,2)`.

## Check

    python tools/lean_check.py submissions/solutions/FORM-22049/artifacts/unbowedgod-shifted-diversity-reduction-lean4/ShiftedDiversity.lean

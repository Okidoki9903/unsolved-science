# FORM-20265: Lean 4 formalization of the published answer (the converse fails)

**This is a formalization of a published result, not a new one.** The mathematics is due to
D. E. Ferreyra, M. Lattanzi, F. E. Levis and N. Thome, *Solving an open problem about the G-Drazin
partial order*, Electronic Journal of Linear Algebra **36** (2020), 55–66,
[doi:10.13001/ela.2020.4965](https://doi.org/10.13001/ela.2020.4965) (open access). The Lean file
checks their counterexamples, and the (ii) ⇒ (i) half of their Theorem 2.4 under the hypothesis
that `B{GD}` is nonempty.

## The problem

For a complex `n × n` matrix `A` with index `k = ind(A)` (the least `k ≥ 0` with
`R(A^k) = R(A^{k+1})`), a *G-Drazin inverse* is a matrix `X` with `AXA = A`, `XA^{k+1} = A^k` and
`A^{k+1}X = A^k` (paper, eq. (1.1)). `A{GD}` is the set of them. Wang and Liu defined
`A ≤GD B` to mean that `A⁻ A = A⁻ B` and `A A⁼ = B A⁼` for some `A⁻, A⁼ ∈ A{GD}` (Definition 1.1).
They proved that `A ≤GD B` implies `B{GD} ⊆ A{GD}` (eq. (2.6)) and left the converse open.

**Question.** Does `B{GD} ⊆ A{GD}` imply `A ≤GD B` for all complex square matrices `A`, `B`?

## The answer (from the paper)

**No.** Example 2.6 (`n = 4`) and Example 3.1 (`n = 3`) give pairs with `B{GD} ⊆ A{GD}` but
`A ≰GD B`. The Algorithm of Section 3 builds such pairs for every `n ≥ 3`. Theorem 2.4 shows that
the converse holds once the space pre-order `A ⪯s B` (`R(A) ⊆ R(B)` and `R(A*) ⊆ R(B*)`) is
added: `A ≤GD B ⟺ (B{GD} ⊆ A{GD} and A ⪯s B)`.

## What `GDrazinConverse.lean` proves

All statements are about `Matrix (Fin n) (Fin n) ℂ`, in namespace `FORM20265`.

| Lean name | Statement |
|---|---|
| `converse_false` | `¬ ∀ n (A B : Matrix (Fin n) (Fin n) ℂ), GD B ⊆ GD A → GDLe A B`: the negative answer. |
| `converse_false₁` | The same for the single-inverse form of Definition 1.1 (`GDLe₁`, mentioned on p. 56). |
| `example31` | Example 3.1: for `A₃ = [0 1 1; 0 0 0; 0 0 0]`, `B₃ = [0 1 0; 1 0 0; 0 0 0]`: `ind A₃ = 2`, `ind B₃ = 1`, `B₃ ∈ GD B₃`, `GD B₃ ⊆ GD A₃`, `¬ SpacePre A₃ B₃`, `¬ GDLe A₃ B₃`. |
| `example26` | Example 2.6 with the paper's 4 × 4 matrices: `ind A₄ = ind B₄ = 2`, the paper's `B⁻` lies in `GD B₄`, `GD B₄ ⊆ GD A₄`, `¬ SpacePre A₄ B₄`, `¬ GDLe A₄ B₄`. |
| `A₄_mul_one_sub_ne_zero` | The paper's own witness in Example 2.6: `A(I − B⁻B) ≠ 0`. |
| `algorithm_t2_d1`, `counterexample_every_size` | Section 3: for every `n ≥ 3` there are `A, B` with `GD B` nonempty, `GD B ⊆ GD A` and `¬ GDLe A B`. These are the Algorithm's output for `t = 2`, `d = 1`, i.e. `A₃`, `B₃` padded with zeros. |
| `counterexamples` | Sizes 3 and 4 in one statement, each with `GD B` nonempty. |
| `GDLe.spacePre` | For all `n`: `A ≤GD B → A ⪯s B` (the composite of (1.5)), proved directly from Definition 1.1. |
| `gdLe_of_GD_subset_of_spacePre` | Theorem 2.4, (ii) ⇒ (i), **assuming `GD B` is nonempty**: `GD B ⊆ GD A → A ⪯s B → A ≤GD B` (also in the single-inverse form, `gdLe₁_of_GD_subset_of_spacePre`). |
| `ind_spec`, `R_pow_ne_of_lt_ind` | For every matrix, `ind A` is the least `k` with `R(A^k) = R(A^{k+1})`. |

The file compiles with Lean 4.33.1 / Mathlib v4.33.1: no errors, no warnings, no `sorry`. Every
declaration it adds depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Not formalized

* Wang–Liu's implication (2.6), `A ≤GD B ⟹ B{GD} ⊆ A{GD}`, so Theorem 2.4 (i) ⇒ (ii) is only half
  done (the `A ⪯s B` half is `GDLe.spacePre`).
* The existence of a G-Drazin inverse for every matrix (the core-nilpotent decomposition (1.2)–(1.3),
  which the paper cites from [13], [16]). This is why Theorem 2.4 (ii) ⇒ (i) carries the hypothesis
  that `GD B` is nonempty. Our examples prove nonemptiness directly (`B₃ ∈ GD B₃`, `B⁻ ∈ GD B₄`).
* Theorems 2.5, 2.10, 2.11, Proposition 2.1, Lemma 2.3, the parametrization of `B{GD}` in Example
  2.6, the minus partial order, the Algorithm for parameters other than `t = 2`, `d = 1`, and the
  paper's remark (p. 63, given without proof) that no counterexample exists for `n = 1, 2`.

## Reading choices

* `R(A)` is the set `{A x : x ∈ ℂⁿ}` (`Set.range`). It has the same elements as the subspace, so
  `R(A) = R(B)` and `R(A) ⊆ R(B)` mean the same either way.
* `ind A := sInf {k | R(A^k) = R(A^{k+1})}`. The examples compute it exactly (equality at `k`,
  failure below `k`), and `ind_spec` shows the set is never empty, so no default value is used.
* `A*` is the conjugate transpose `Aᴴ`.
* `GD B ⊆ GD A` is proved straight from (1.1) by matrix identities. For Example 3.1,
  `AXA = AX(B²A) = A(XB²)A = ABA = A`. The paper's parametrization (1.3) is not used.
* `A ≰GD B` is derived, as in the paper, from `A ⋠s B` and (1.5). The witness that `R(A*) ⊄ R(B*)`
  is a matrix unit `W` with `BW = 0` and `AW ≠ 0` (an auxiliary matrix, not from the paper). For
  Example 2.6 the paper's own witness `A(I − B⁻B) ≠ 0` is also proved.
* Definition 1.1 is formalized with two inverses, as the paper states it. The single-inverse
  variant implies it, so it is refuted as well.

## Limits

* Checked with Lean 4.33.1 / Mathlib v4.33.1, not with the site's Lean 4.36.0 / Mathlib v4.36.0.
  The concrete matrix identities use one pattern, `ext i j; fin_cases i <;> fin_cases j <;> norm_num
  [defs, Matrix.mul_apply, Fin.sum_univ_succ]`. Nonzero entries of literal matrices are checked by
  `rfl`.
* The section proving `ind_spec` uses `LinearMap.eventually_iInf_range_pow_eq`. Nothing else uses
  that section, so if that lemma has been renamed it can be deleted without affecting the other
  results.

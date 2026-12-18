# ARXM-30164: Lean 4 check of Zălinescu's answers on the quasi relative interior

Source: C. Zălinescu, *On three open problems related to quasi relative interior*, [arXiv:1406.2533v1](https://arxiv.org/abs/1406.2533v1).
The mathematics is Zălinescu's. This contribution is a machine-checked formalization of his answers and does not claim a new discovery.

## Definitions (as in the paper)

For a convex set `C` in a real topological vector space `X`:

- `cone A = [0,∞)·A`
- `qi C = {x ∈ C | cl cone(C − x) = X}`, the quasi interior (Borwein–Goebel)
- `qri C = {x ∈ C | cl cone(C − x) is a linear subspace}`, the quasi relative interior (Borwein–Lewis)

## The three problems and the checked answers

| Problem | Answer | Lean theorem |
| --- | --- | --- |
| Borwein–Goebel (2003, p. 2548): can `qri C + qri D` be a proper subset of `qri(C + D)`? | **Yes.** Example 2, in `ℓ²` | `borwein_goebel_question_one`, using the general inclusion `qri_add_subset` (Prop. 1 (6)) |
| Grad–Pop (2014, p. 26) conjecture: if `A, B` are convex and `qi B ≠ ∅`, then `A + qi B = qi(A + B)` | **False.** Example 2 | `grad_pop_conjecture_false` |
| Borwein–Goebel (2003, p. 2548): can `qri(C ∩ D) ⊆ qri C ∩ qri D` fail when `qri C ∩ qri D ≠ ∅`? | **No.** Proposition 3 (ii) | `qri_inter_subset` |

Example 2 takes `X = ℓ²`, `x = (1/n)_{n≥1}`, `C = [0,1]·x` and `D = ℓ₁⁺` (the nonnegative summable sequences). `zalinescu_example_two` checks that `x ∈ qi(C + D)`, `x ∉ C + qi D`, `x ∉ qri C + qri D` and `qi D ≠ ∅` (it contains `(2^{-n})`).

Proposition 3 is proved for any real topological vector space that is locally convex. The paper's Hausdorff assumption is not needed. The proof uses Mathlib's geometric Hahn–Banach theorem (`geometric_hahn_banach_closed_point`) to prove the support-functional characterization (8): if `x₀ ∈ C \ qri C`, some continuous linear functional attains its infimum over `C` at `x₀` but is not constant on `C`. Part (i) of Proposition 3 is proved without assuming that `C` is convex.

## Check

```sh
python tools/lean_check.py submissions/solutions/ARXM-30164/artifacts/josephcarlo102480-beep-zalinescu-qri-lean4/QuasiRelativeInterior.lean
```

Lean 4.36.0 with Mathlib v4.36.0. The file compiles with exit code 0 and no warnings. It contains no `sorry`, `admit`, `axiom` or `native_decide`. The axiom audit over all 59 declarations finds only `propext`, `Classical.choice` and `Quot.sound`.

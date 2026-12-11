# FORM-21572 · Sufficient stability region

The last paragraph of §2 in Shaikhet (2024) asks for a necessary and sufficient criterion or a strict improvement of (2.5). This artifact proves the sufficient-region alternative for the same continuous-time equation under the lagged conditional noise specification of the public audit. [Source paper](https://doi.org/10.15559/24-VMSTA253) · [Specification audit #2393](https://github.com/Okidoki9903/unsolved-science/pull/2393)

The accompanying [manuscript](manuscript.pdf) states the model, proves the two sufficient criteria and computes the strict witness. [Archived preprint](https://doi.org/10.5281/zenodo.24702338) · [Lean companion release](https://github.com/Concretizzare/distributed-delay-mean-square-stability/releases/tag/v1.0.0)

The Lean companion is licensed under Apache 2.0. The manuscript is licensed under CC BY 4.0.

With `h > 0`, the noise at `u > 0` has conditional mean zero and conditional second moment one given the available information at `u-h`. The history on `[-2h,0]` is jointly measurable and adapted. The model includes stationary noises and the proof is uniform over all compatible laws. The same assumptions apply to the original and the quadratic criteria. On the full printed marginal-only noise class, the audit exhibits instability inside the original sufficient region.

The definitions `distributed` and `update` retain the Lebesgue integral and both point delays in the source equation. For `h > 0`, `oldRate < 1` is the squared form of (2.5), with `oldRate = (|a₀| + |a₁| + |b|h)² + σ²`. In the quadratic criterion, `QuadraticCertificate` represents the matrix after dividing by its positive first diagonal entry. This gives first diagonal entry one, a strict determinant bound `c² < d`, and the same contraction test as the manuscript. `LaggedNoise` and `UniformStable` give the shared noise model and the order of quantifiers for the rate bound.

| Lean declaration in `Form21572` | Statement |
| --- | --- |
| `exists_solution_of_interval_history` | Existence from an adapted, jointly measurable interval history under a complete filtration. |
| `sufficientRegion_stable` | Uniform exponential mean-square stability for the union, with constants selected before the noise law and history. |
| `shaikhetRegion_ssubset` | The old sufficient region is a strict subset of the union. |
| `strictly_beyond_old` | Positive witness `h=1`, `a₀=a₁=1/4`, `b=1/1000`, `σ=9/10`. |

From the catalog root with the pinned Lean and Mathlib installed, run

```sh
python3 tools/lean_check.py --require-compile \
  submissions/solutions/FORM-21572/artifacts/concretizzare-strict-sufficient-enlargement/FORM21572.lean
```

Source SHA-256 `96b3cef2b2d1aac027a1ff31c679251c31c57534db728e6e6a783c28b4a390d6`. The checker was run locally with Lean 4.36.0 and Mathlib 4.36.0. It passed 1/1 file and audited 175 declarations, with only `propext`, `Classical.choice`, and `Quot.sound`.

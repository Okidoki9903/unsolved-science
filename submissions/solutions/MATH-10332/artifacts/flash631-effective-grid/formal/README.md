# Lean proof of finite mass restoration

[Restoration.lean](Restoration.lean) checks the finite part of the transfer for a general linearly ordered commutative ring and arbitrary finite grids. The file imports `Std`. It uses the algebra and order classes supplied by `Lean.Grind` and `Std`.

- `overlapIncrement` proves the unnormalized overlap bound for any finite permutation. If the two increments are nonnegative, the summand difference is exactly $\alpha_i(q_{\sigma(i)}+\beta_{\sigma(i)})+p_i\beta_{\sigma(i)}$. The assumptions $p_i\le1$ and $q_i+\beta_i\le1$ bound this by $\alpha_i+\beta_{\sigma(i)}$. The permutation preserves the sum of the second increment.
- `exactRefill` fills any one demand between zero and the total available capacity. `refillPairAtMost` fills two prescribed nonnegative demands when their sum fits. `splitRefill` allocates every capacity when the two demands sum to the total. All allocations vanish off the capacity grid.
- `restoreGrid` combines the bounds. Nonnegative exterior values are discarded, the resulting mass deficits are allocated within the interior, and each original mass is restored separately. The same pair of restored arrays satisfies the overlap bound simultaneously for every permutation of the full grid.
- `cyclicPerm` proves that modular translation is a permutation of `List.finRange n`. `overlapIncrementCyclic` and `restoreCyclic` cover cyclic overlap sums. `restoreMidpoints` specializes the restoration to $4n$ indices with the first $2n$ interior and both input masses equal to $n$. It includes every shift, including zero.

In `restoreMidpoints`, the error is the sum of the capacities $1-(p_i+q_i)$ on the interior. For the real-valued application, multiplying by the positive factor $1/n$ gives the analytic error $\delta$. The checked theorem is stated for the abstract algebraic operations. This standalone file has a local rational instance through `Std`. A separate Lean real-number instantiation and the circle convolution, Fourier quadrature, and interpolation arguments are outside the scope of this file. The [analytic audit](../audit/README.md) gives those transfer steps in prose.

Run the following from this directory.

```powershell
lean -j 1 Restoration.lean
```

Lean 4.36.0 checked the file and reported only `propext`, `Classical.choice`, and `Quot.sound` for all nine audited declarations. [Build and axiom transcript](lean-check.txt)

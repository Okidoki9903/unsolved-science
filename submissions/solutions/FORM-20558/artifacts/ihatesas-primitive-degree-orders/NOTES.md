# Closing the order quantifier of Question 4.2

The merged solution `ihatesas-primitive-degree-interval-gaps` enumerates all
2^27 **order-3** dimension-3 zero patterns and finds no non-interval degree set.
Question 4.2 of Yuan–He–You quantifies over every order `m >= 3`, so that sweep
alone proves the positive side only at `m = 3`. This artifact closes the gap.

**Order lifting.** If `a[u][i2..im] = b[u][i2][i3]`, every tuple in `S^(m-1)`
has its first two entries in `S`, so the `S_k` recurrence is identical for the
order-`m` tensor `A` and the order-3 tensor `B`. Hence `gamma_j(A) = gamma_j(B)`:
every order-3 example embeds in every order `m >= 3`. Checked here on genuine
order-`m` tensors with the direct recurrence for `m = 3..6`; the seven-entry
witness keeps `gamma = (6,5,3,6)` in every case.

**Dimension 3, order `m >= 4`.** A tuple of length `m-1 >= 3` can exhibit every
subset of `S`, so the recurrence is iteration of
`F(S) = {u : exists a tuple in S^(m-1) with a[u][tuple] > 0}`, a monotone map
`2^[3] -> 2^[3]` with `F(empty) = empty`. Conversely every such map is realised
by `a[u][tuple] = 1` iff `u in F(set(tuple))`, because `F(S)` is the union of
`F(T)` over `T subset S`. A monotone map is a triple of monotone Boolean
functions (one per output bit), and `F(empty) = empty` removes only the
constant-1 function: `19^3 = 6859` maps. All are enumerated here: 442 are
primitive and none has a non-interval degree set.

**Order 3 is a subset.** At `m = 3` a tuple has length 2, so only subsets of
size at most 2 occur; `F(full) = full`, for instance, is monotone and fixes the
empty set but is not induced by any order-3 tensor. The merged 2^27 sweep covers
`m = 3` directly, and the 6859-map enumeration is a superset check there.

**Dimension 2.** `gamma_j <= (n-1)^2 + 1 = 2` by Theorem 1.10, so the degree set
lies in `{1,2}`; for `n = 1` it is `{1}`. Exhaustive sweeps at orders 3 and 4
(256 and 65,536 patterns, 48 and 12,288 primitive) give max `gamma = 2` and
interval degree sets throughout.

Together: for every order `m >= 3` and dimension `n`, the j-degree set of a
primitive nonnegative tensor is an integer interval exactly when `n <= 3`, and
counterexamples with degree set `{3,5,6}` exist at every `(m,n)` with `n >= 4`.

Run `python3 orders.py`; it prints one PASS/FAIL line per claim and exits 0 only
if all pass.

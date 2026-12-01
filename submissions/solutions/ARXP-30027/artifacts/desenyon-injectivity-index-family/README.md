# Injectivity index of normal MPS: an explicit family with i(A) = D² − D + 1 (ARXP-30027, Question 3)

Source: Cirac, Garre-Rubio and Pérez-García, *Mathematical open problems in Projected Entangled Pair States*
(arXiv:1903.09439). **Question 3:** "Which is the optimal upper bound for the injectivity index of a normal MPS
in terms of its bond dimension?"

For Kraus matrices A_1, …, A_d ∈ M_D, the **injectivity index** i(A) is the least n such that the span of all
products A_{i1}⋯A_{in} is all of M_D. The MPS is normal iff such an n exists.

**Known bounds, as far as I could check:**
- *Upper bounds:* (D²−d+1)D² (Sanz, Pérez-García, Wolf and Cirac 2010), then 2D²(6+log₂D) (Michałek and Shitov,
  arXiv:1809.04387). A tighter D²+2D−4 is quoted in arXiv:2512.11968, citing "recent work".
- *Explicit lower bound:* **D² − D**, from Example 1 of Sanz et al. (arXiv:0909.5347). That example is a cyclic
  shift together with one matrix unit. The classical Wielandt examples give D² − 2D + 2.
- *Other lower bounds:* Jia and Capel (arXiv:2301.08241) state Θ(D²) for rank-one pairs, with no exact constant.
- I found **no explicit construction exceeding D² − D** in arXiv:0909.5347, 1809.04387, 1811.05502, 2301.08241
  or 2512.11968. This literature check is limited to those five papers.

## Results (d = 2, all exact over Q unless marked)

**1. An explicit family with i(A) = D² − D + 1.** For D ≥ 4, take

```
A1:  e_k -> e_{k-1}  (k = 4, ..., D-1),   e_3 -> e_0,   e_0 -> e_1 + e_2,   e_2 -> e_1,   e_1 -> 0
A2 = |e_{D-1}><e_1|                       (a single matrix unit)
```

- i(A) = D² − D + 1 for **D = 4, …, 12, verified exactly over Q** (`family_exact.py`). Mod-p screening agrees up
  to D = 10.
- For D = 3, …, 9, dim S_n increases by exactly 1 per step, except for exactly D − 2 jumps of 2. Since dim S_1 = 2,
  that gives n = (D² − 2) − (D − 2) + 1 = D² − D + 1.
- For D = 3 the same A1 with A2 = |e_0⟩⟨e_1| gives i(A) = 7 = D² − D + 1.
- This beats the D² − D example of Sanz et al. by one for every D ≥ 3. **Conjecture:** i(A) = D² − D + 1 for every
  D ≥ 4 for this family. That is verified for D ≤ 12, not proved.

**2. Exhaustive search, D = 3.** Over all 2¹⁸ = 262,144 pairs of 0/1 matrices, the largest injectivity index is
**7 = D² − D + 1**, attained by 204 pairs (`injidx_modp.py 3`).
- *Method:* ranks are computed over GF(p). Rank over GF(p) is at most rank over Q, so a full span mod p certifies
  i_Q ≤ n.
- Pairs that never become full mod p were re-checked with a second prime.
- The extremal examples were re-verified exactly over Q.
- *Caveat:* a pair whose span is never full modulo *both* primes but full over Q would be missed. That is
  extremely unlikely, but not excluded.

**3. Restricted search, D = 4.** A1 ranges over all 2¹⁶ 0/1 matrices and A2 over the 16 matrix units, giving
1,048,576 pairs. The largest index is **13 = D² − D + 1**, attained by 144 pairs and verified exactly over Q
(`injidx_d4.py`).

**4. Heuristic searches (not exhaustive).** Hill-climbing uses bit-flip or sign-flip moves, accepts non-decreasing
exact GF(p) index, and runs 9 independent workers per case (`climb.py`, `climb_signed.py`). Every worker plateaued at
exactly D² − D + 1 and none went above it:

| Case | Searched | Plateau |
|---|---|---|
| D = 4 | both matrices general 0/1, 240 s | 13 |
| D = 5 | both matrices general 0/1, 300 s | 21 |
| D = 3 | entries in {−1, 0, 1}, 150 s | 7 |
| D = 4 | entries in {−1, 0, 1}, 150 s | 13 |

This suggests a sharper **conjecture for d = 2: the optimal injectivity index is exactly D² − D + 1**, at least for
small D. It is supported only by these searches and the exhaustive D = 3 result.

So within 0/1 tensors with d = 2, D² − D + 1 is the best value at D = 3 (all pairs) and at D = 4 (rank-one A2). This
is evidence that the true optimum is at least D² − D + 1 and possibly close to it, compared with the O(D² log D) upper bound.

## Files

| File | Purpose |
|---|---|
| `injidx.py` | exact injectivity index over Q (`index_exact`) |
| `injidx_modp.py` | exact GF(p) screening; exhaustive D = 3 search |
| `injidx_d4.py` | D = 4 search (A2 a matrix unit) |
| `family.py`, `family_exact.py` | the family and its exact verification |
| `climb.py`, `climb_signed.py` | heuristic hill-climbing searches |
| `verify_family.py` | standalone exact check (pure Python, no numpy) for chosen D |

## Limitations

- d = 2 only.
- The general-D formula is a conjecture, verified for D ≤ 12.
- The search results are the maxima *within the searched classes*, not the global optimum.
- The literature comparison is limited to the five papers listed above.

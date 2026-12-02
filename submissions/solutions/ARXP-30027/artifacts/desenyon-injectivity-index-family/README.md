# Quantum Wielandt: an explicit family with injectivity index D² − D + 1 and channel primitivity index D² − D + 1 (ARXP-30027, Questions 2 and 3)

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
- This beats the D² − D example of Sanz et al. by one for every D ≥ 3. **Theorem (proved for every D ≥ 4, `PROOF.md`):** i(A) = D² − D + 1.
  Words containing A2 factor through rank one, so dim S_n counts the pairs (a, b) with n − 1 − a − b in the
  numerical semigroup ⟨D−1, D⟩, and full span needs a window of 2D − 1 consecutive elements. Exact computation
  confirms it for D = 3..12.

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

**5. Exhaustive check beyond Theorem 3, D = 4.** A1 ranges over all 64 strictly upper-triangular 0/1 matrices
(nilpotent) and A2 over **all** 65,536 0/1 matrices (any rank), about 4.2M pairs, screened exactly over GF(p) with
two primes (`search_d4_nilA1_anyA2.py`). The maximum injectivity index is **13 = D² − D + 1**, confirmed exactly over
Q for a maximizer. So, within 0/1 matrices at D = 4, an A2 of rank ≥ 2 does not beat the rank-one optimum of
Theorem 3 when A1 is nilpotent.

**6. General A1, rank-one A2 (hill-climbing, not exhaustive).** A1 has entries in {−1, 0, 1} and need not be
nilpotent; A2 = xyᵀ with x, y ∈ {−1, 0, 1}^D (`climb_rank1.py`, 9 workers × 120 s). Every worker plateaued at exactly
D² − D + 1 for D = 3, 4 and 5. Theorem 3's semigroup argument does not extend directly to non-nilpotent A1: powers
A1ⁿ and wrap-around terms also contribute. For example, the Sanz et al. shift-plus-matrix-unit example has semigroup
⟨D−1, 2D−1⟩, whose conductor is far above D², yet its index is D² − D. So "rank-one A2 ⇒ i(A) ≤ D² − D + 1" remains a
conjecture, supported by this search.

This suggests a sharper **conjecture for d = 2: the optimal injectivity index is exactly D² − D + 1**, at least for
small D. It is supported only by these searches and the exhaustive D = 3 result.

So within 0/1 tensors with d = 2, D² − D + 1 is the best value at D = 3 (all pairs) and at D = 4 (rank-one A2). This
is evidence that the true optimum is at least D² − D + 1 and possibly close to it, compared with the O(D² log D) upper bound.

## Question 2: primitivity index above the classical Wielandt bound

**Question 2** of arXiv:1903.09439 asks: "Which is the optimal upper bound for the primitivity index of a primitive
quantum channel T acting on M_{D×D}?" Here p(T) is the least n such that T^n maps every nonzero PSD matrix to a
positive definite one.

**Known bounds.**
- *Upper:* 2(D−1)². Rahaman (arXiv:1807.06872) proves it for trace-preserving Schwarz maps; Ekblad
  (arXiv:2504.21638) extends it to all primitive 2-positive maps.
- *Lower:* the classical Wielandt value (D−1)² + 1 = D² − 2D + 2, attained by stochastic matrices. The literature
  cites it only to show that O(D²) is the right order.
- None of arXiv:0909.5347, 1807.06872, 1809.04387, 2301.08241 or 2504.21638 exhibits a channel with p(T) above the
  classical value. Ekblad and Rahaman both say that sharpness is open.

**Result.** Let T = E_A, X ↦ A1 X A1ᵀ + A2 X A2ᵀ, for the family above.
- *Primitivity:* T is primitive because the MPS is normal.
- *Rescaling to a channel:* rescaling by the Perron eigenvector of T* gives a CPTP channel. This is a similarity,
  so it preserves every rank and hence p.
- *Lower bound:* take the witness **v = e_0 − e_2 + Σ_{k≥3} (−1)^k e_k**. Exact iteration of T on vvᵀ shows that
  T^{D²−D}(vvᵀ) is singular, so p(T) ≥ D² − D + 1.
- *Upper bound:* p(T) ≤ i(A) = D² − D + 1. If the words of length n span M_D, they map any v onto C^D.

So **p(T) = D² − D + 1 exactly**, proved for every D ≥ 4 (`PROOF.md`, Theorem 2: the dual witness needs a window of
D consecutive elements of ⟨D−1, D⟩) and computed exactly for D = 3, …, 12:

| D | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|
| p(T) | **7** | **13** | **21** | **31** | **43** | **57** | **73** | **91** | **111** | **133** |
| classical (D−1)²+1 | 5 | 10 | 17 | 26 | 37 | 50 | 65 | 82 | 101 | 122 |

**Consequence.** For every D ≥ 3, the optimal quantum Wielandt bound for channels with two Kraus operators
is at least D² − D + 1. That exceeds the classical (D−1)² + 1 by D − 1. A qutrit channel already needs 7 steps,
where any primitive 3×3 stochastic matrix needs at most 5.

**How the witness was found.** `exact_primitivity.py` uses the exact criterion "T^n(vvᵀ) is singular for some v ⟺ S_n^⊥
contains a rank-one matrix". At n = D² − D, S_n^⊥ is 1-dimensional and spanned by the rank-one matrix uvᵀ; the
witness is its row vector. Earlier sparse witnesses gave only D² − 2D + 5.

*Check:* `python3 verify_primitivity.py 3 4 5 6 7 8 9 10 11 12` (pure Python, exact, about 2 s). It iterates the channel
itself, which is independent of the word-span computation used for i(A). By comparison, Example 1 of Sanz et al. reaches
only the classical value over the same witness search.

## Files

| File | Purpose |
|---|---|
| `injidx.py` | exact injectivity index over Q (`index_exact`) |
| `injidx_modp.py` | exact GF(p) screening; exhaustive D = 3 search |
| `injidx_d4.py` | D = 4 search (A2 a matrix unit) |
| `family.py`, `family_exact.py` | the family and its exact verification |
| `search_d4_nilA1_anyA2.py` | exhaustive D = 4 search, nilpotent A1 with any A2 |
| `climb_rank1.py` | hill-climb: general A1, rank-one A2 |
| `climb.py`, `climb_signed.py` | heuristic hill-climbing searches |
| `verify_primitivity.py` | exact primitivity index (witness lower bound by channel iteration, plus p ≤ i) |
| `exact_primitivity.py`, `witness_check.py` | rank-one-in-complement criterion; witness extraction |
| `check_theorem3.py` | exhaustive check of the class-optimality theorem |
| `PROOF.md`, `check_proof.py` | proof for all D ≥ 4 and machine check of its lemmas |
| `verify_family.py` | standalone exact check (pure Python, no numpy) for chosen D |
| `caseB/d3_complete.py` | Theorem 6: exact proof of the rank-one bound for every case-B instance with D = 3 (sympy) |
| `caseB/d3_reduction_check.py` | Theorem 6: random cross-check of the normal-form reduction (pure Python, exact) |
| `caseB/check_thm5_prop8.py` | Theorem 5 family for D = 2..8 and Proposition 8 (m = 2) on random instances (pure Python) |
| `caseB/d4_complete.py`, `caseB/d4_complete.log` | Theorem 9: stratified exact proof for D = 4, m = 3, 4 (sympy; about 20 min) |
| `caseB/d4_normalform_check.py` | Theorem 9: random cross-checks of the D = 4 normal forms and generic-stratum bounds (pure Python) |
| `caseB/mD_explore.py` | m = D scans: index depends only on χ mod constant; maximizers (numpy) |
| `caseB/rank1_auto.py`, `caseB/auto_d{5,6,7}.log` | Theorem 12: fully automatic exact proof of the rank-one bound in case B for D = 5, 6, 7 (sympy; seconds to ~4 min) |
| `caseB/rank1_crosscheck.py`, `caseB/crosscheck_d{5,6,7}.log` | Theorem 12: random cross-checks of the general normal form, the span shift and the bound (pure Python) |
| `caseB/d5_complete.py`, `caseB/d5_strata.py` (+ logs) | Theorem 12, D = 5: hand-listed strata and exact checks (independent of `rank1_auto.py`) |
| `caseB/d5_crosscheck.py`, `caseB/d5_crosscheck.log` | Theorem 12, D = 5: cross-checks of the f = z^m q/χ̃ formula and normal form (pure Python) |
| `prim3/qutrit_optimal.py` | Theorem 10: exact computer part of the proof that every primitive qutrit CP map has p ≤ 7 (sympy, seconds) |
| `prim3/primidx.py`, `prim3/climb_p.py` | exact qutrit primitivity index; hill-climb search for p = 8 (none found) |
| `general/tight_points.py`, `general/s1_search.py`, `general/s1_runs.py` | Lemma 11 (general D): tight point runs ≤ 2D−2 (brute force), and evidence for the class 𝒜 ⊆ K·Diag |

## Limitations

- d = 2 only. For this family the values are proved for all D ≥ 4 (D = 3 by computation).
- **Optimality.** Within the class "A1 nilpotent, A2 rank one", D² − D + 1 is proved optimal (PROOF.md, Theorem 3,
  via Schur's bound on Frobenius numbers; checked exhaustively for D = 3, 4 by `check_theorem3.py`). Whether it is
  optimal for all d = 2 tensors is open (search evidence only).
- **Rank-one A2, general A1 (PROOF.md, Theorems 4–6, 9 and 12, Proposition 8).** Write m = gcd{b+1 : yᵀA1^b x ≠ 0, b < D}.
  - m = 1: i(A) ≤ D² − D + 1 for every D (Theorem 4).
  - All m, D ≤ 7: the same bound, by exact computer-assisted proofs over all complex A1 and y (Theorem 6,
    `caseB/d3_complete.py`; Theorem 9, `caseB/d4_complete.py`; Theorem 12, `caseB/rank1_auto.py` for D = 5, 6, 7).
    Together with Theorem 4, the rank-one bound is now **proved unconditionally for D ≤ 7**, and it is sharp there.
  - m = 2, every D ≥ 4: i(A) ≤ 4D − 3 + 2(⌊D/2⌋−1)², about D²/2 (Proposition 8).
  - In general, the bound is proved once D is roughly m² or larger (Proposition 8).
  - Sharpness: a second, non-nilpotent family attains exactly D² − D + 1 for every D, inside the case m = D:
    A1 = companion of t^D + ⋯ + t, A2 = e_0e_{D−1}ᵀ (Theorem 5, proved for all D, checked for D = 2..8).
  - Open: m ≥ 3 for D = 8, 9 and larger m (≳ √D) for D ≥ 10. `rank1_auto.py D` applies to any D, but its cost grows
    quickly. For m = D the index depends only on the characteristic polynomial modulo its constant term (Lemma 5).
- **Qutrit channels, all Kraus ranks (PROOF.md, Theorem 10).** Every primitive CP map on M_3 has primitivity index
  ≤ 7, and 7 is attained. So the optimal primitivity-index (strict positivity) Wielandt bound at D = 3 is exactly
  7 = D² − D + 1. Proof by hand plus a seconds-long exact Groebner check (`prim3/qutrit_optimal.py`). This does not
  settle the D = 3 *injectivity* index for arbitrary normal MPS, and says nothing about D ≥ 4.
- The search results are the maxima *within the searched classes*, not the global optimum.
- The literature comparison is limited to the five papers listed above.

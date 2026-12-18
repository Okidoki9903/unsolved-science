# The order of the minimax aperiodic correlation of K polyphase sequences is √L, for every K and every L

## Target and sources

FORM-21136 is W. H. Mow's keynote *Aperiodic Sequence Design and McEliece's Open Problem* (IWSDA 2017). Only its
bibliographic record is public (HKUST repository 1783.1-89949: no abstract, no text). The problem is taken from:

- H. Liu and Z. Liu, arXiv:2601.16599 (January 2026, text read): "In 1980, McEliece first considered the following
  problem: Given any fixed K, what is the order of δ_max(S) in terms of L?" Here S is a set of K sequences of length
  L and δ_max(S) is the largest magnitude among all aperiodic cross-correlations and all out-of-phase aperiodic
  autocorrelations. The abstract calls the design of order-optimal (δ_max = O(√L)) polyphase sets a "long-standing
  open problem".
- Abstract of W. H. Mow, *On McEliece's open problems on minimax aperiodic correlation*, ISIT 1994: for given K and L
  it defines the minimax aperiodic correlation C_mm, the smallest possible δ_max, and examines McEliece's upper
  bound obtained from binary sequences.

## Result

For every K >= 2 and every L >= 1, over the polyphase alphabet (all roots of unity) as well as over the whole unit
circle,

    √L / 2  <=  C_mm(K, L)  <=  110 K² √L .

So for each fixed K the order is exactly √L, along all lengths L. The families are explicit:

    a^(q)_t = exp(2πi (L+1) t² / (2qL)),   q = 1, …, K,   0 <= t < L,

with entries in the 2qL-th roots of unity, autocorrelation sidelobes at most √(KL), and cross-correlations at most
110 K² √L. (Floating-point check, not part of the proof: for K = 2, 3, 4, 6 and eight lengths between 10 and
30000 the largest autocorrelation was at most 1.2 √L and the largest cross-correlation at most 2.1 √L.)

## What was known

- K = 2, all L: Mow (1993) with a Chu sequence and its conjugate, constants 1.487 (L even) and 1.122 (L odd).
- K > 2: according to arXiv:2601.16599, no progress before that paper, apart from a zero-padded (not unimodular)
  family of Mow. That paper proves O(√L) for K even when L is a large odd number with L = 1 modulo an integer
  depending on K and least prime factor larger than K, and for L prime (Alltop sequences).
- Those special lengths already show that √L is attained infinitely often. New here: every length L, every K, one
  elementary argument, and a formal proof. The √L lower bound is Welch's and is classical.
- The sequences are quadratic chirps. The q-th one is a length-L segment of a Chu-type sequence exp(πi u t²/(qL))
  with u = L + 1, so the family is not a departure from Chu sequences; what differs from earlier sets is the choice
  of periods qL instead of decimations at the common period L.

## Proof

*Autocorrelation.* At shift τ the product a_t conj(a_{t+τ}) is a geometric progression of frequency
cτ, c = (L+1)/(qL). Write τ = qs + r. Modulo 1 this frequency is θ = (r + τ/L)/q. Let N = L - τ and x = |R(τ)|, so
x sin(πθ) = |sin(πNθ)|. If θ >= 1/2 then 1 - θ >= N/(qL) and x <= min(N, qL/2N). If θ < 1/2 and r >= 1 then
x <= q/2. If r = 0 then θ = s/L, Nθ = s - τs/L, and x <= min(2τ, qL/2τ). In all cases x² <= qL.

*Cross-correlation, p < q.* The phase is (L+1)(q-p)/(2pqL) t² plus a linear term. Put m = 2pq and D = q - p. On each
class t = ms + r the phase is, modulo 1, (Dm/L) s² plus a linear term in s: the rational part D t²/m becomes an
integer. So each class is a quadratic sum with second derivative 2μ, μ = Dm/L, of length at most L/m. Kusmin-Landau
on the pieces where the increments stay away from integers, and the trivial bound near them, give
|sum| <= (8μN' + 1) · 6/√μ with μN' <= D. Summing the m classes gives 54 √(Dm) √L + m <= 110 K² √L.

*Lower bound.* For two sequences, sum_τ |R_ab(τ)|² = sum_τ R_aa(τ) conj R_bb(τ), hence L² <= (4L-3) δ².

## Scope

- Settled: McEliece's order question for polyphase and for general unimodular sequences, fixed K, all L.
- **Not settled:** binary sequences or any other fixed finite alphabet. McEliece's own construction is binary, and
  no proof of O(√L) for binary sets is known to us. If the entry is meant to be the binary question only,
  this result does not answer it.
- The dependence on K (here K²) is not claimed to be optimal; sharp constants are not addressed.
- Not read: the keynote, the ISIT 1994 paper beyond its abstract, Mow's thesis, and McEliece's 1980 article (the
  publisher refuses automated access). Statements about them come from arXiv:2601.16599 and from the abstracts.

## Lean

`MinimaxAperiodic.lean`: `explicit_family`, `minimax_order`, `minimax_isTheta_polyphase`,
`minimax_isTheta_unimodular`, `kusmin_landau`, `quad_sum`, `welch_pair`.
Check with `python tools/lean_check.py <path>/MinimaxAperiodic.lean`.

# An integer completely positive matrix with no rational cp-factorization

## Target

Berman, Dür and Shaked-Monderer, *Open problems in the theory of completely positive and copositive
matrices*, Electron. J. Linear Algebra 29 (2015) 46-58, the source of FORM-20064, Section 4.1, p. 52:

> Given a matrix A ∈ CP_n all of whose entries are integral, does A always have a rational
> cp-factorization? By a rational cp-factorization of A ∈ CP_n, we mean a representation of the form
> A = Σ αᵢ bᵢ bᵢᵀ, where αᵢ ∈ Q, bᵢ ∈ Qⁿ for all i.

As in every cp-factorization, αᵢ ≥ 0 and bᵢ ≥ 0 (this is spelled out in arXiv:1701.03148; without it
every rational symmetric matrix qualifies and the question is empty).

## Prior art

Dutour Sikirić, Schürmann and Vallentin (arXiv:1701.03148, 2017) prove that the answer is yes for rational
matrices in the **interior** of CP_n and write that the boundary remains. Laffey and Šmigoc
(arXiv:1802.04129) settle n = 2. The question is called open in arXiv:1807.01382 and in
arXiv:2303.17310. Searches on 2026-11-30 found no answer for the boundary.

## Result

**No.** The matrix

    A = [  9  8 12   6  35  45  14  26 ]
        [  8 18  6  24  14  26  70  90 ]
        [ 12  6 39  30  99  81  60  30 ]
        [  6 24 30  79  58  27 203 167 ]
        [ 35 14 99  58 260 230 104  46 ]
        [ 45 26 81  27 230 255  41  59 ]
        [ 14 70 60 203 104  41 537 473 ]
        [ 26 90 30 167  46  59 473 517 ]

is completely positive and has no rational cp-factorization. Padding with zeros gives an example of every
order n ≥ 8.

| Lean theorem | content |
|---|---|
| `isCP_A` | A = B Bᵀ with B real, entrywise nonnegative, 8 × 6 |
| `not_hasRationalCPFactorization_A` | A has no rational cp-factorization, with any number of terms |
| `counterexample_of_order` | an example for every order n ≥ 8 |
| `answer_is_no` | the universally quantified question is false |

## Proof

1. A = H Q Hᵀ with H of size 8 × 4 and Q = [[9,8,12,6],[8,18,6,24],[12,6,39,30],[6,24,30,79]]. Four
   integer kernel vectors force every b used in a factorization to be H x with x = (p, q, r, s) in the cone
   K = {x : H x ≥ 0}.
2. Put w = √2 and
   F = 48w p² - 96 pq + 24w q² + ((18 - 36w)p + 28q) r + (28p + (9 - 18w)q) s.
   F is orthogonal to A, and F ≥ 0 on K. Indeed F is affine in (r, s) and
   - F = 24w (wp - q)² + V r + W s,
   - F = 6((1+w)p - (w-1)q)² + V (r - p) + W (s - 2q),
   - F = 6((2-w)p - (2+w)q/2)² + V (r - 2p) + W (s - q),

   with V = (18 - 36w)p + 28q and W = 28p + (9 - 18w)q. According to the signs of V and W, one of the
   three lines together with two facets of K gives F ≥ 0 (`key`).
3. Hence F(x) = 0 for each x used, so p = q = 0 or q/p is one of √2, 3 + 2√2, 6 - 4√2. If x is rational,
   only p = q = 0 is left (`key_rat`). Then A₀₀ = Σ α p² = 0, but A₀₀ = 9.
4. The real factorization uses the three irrational rays and three rays of the face p = q = 0, with
   weights 2w, 6 - 4w, 3 + 2w, 127 - 88w, 124w - 175, 68 - 48w (all positive).

Where it comes from: the semidefinite system S T ≥ 8, (3 - S)(3 + T) ≥ 1, (3 + S)(3 - T) ≥ 1, S > 0 has
rational data and the single real solution S = T = 2√2. Each inequality is the positivity of the 2 × 2
block carried by one of the three planes; the face p = q = 0 absorbs the dependence on S and T, so that
the total is integral.

## Scope

- Settled: the rational cp-factorization question of Section 4.1, in the negative, for every n ≥ 8.
- Consequence: the certificate for membership in CP_n that the source hopes for (a rational
  cp-factorization of polynomial size) does not exist in general. Whether membership is in NP stays open.
- Not settled: orders n < 8, and the other questions of the survey (pₙ, DJL at n = 6, extreme rays,
  angles, cutting planes).

## Reproduction

    python tools/lean_check.py submissions/solutions/FORM-20064/artifacts/unbowedgod-integer-cp-no-rational-factorization/IntegerCPNoRationalFactorization.lean

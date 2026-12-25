# An absolute discrepancy bound for actual juggler OE fibers

Let J send an even integer to the floor of its square root and an
odd integer to the floor of its three-halves power. Write OE for
a starting value that is odd and whose first image is even.

For an integer m, let Hₘ count odd n in the half-open interval
[m^(4/3), (m+1)^(4/3)), and let Gₘ count those for which J(n) is
even. Then, as M goes to infinity,

    ∑_{M ≤ m < 2M} |Gₘ − Hₘ/2| = O(M^(10/9)).

Consequently the count of OE starts n ≤ X with J²(n) in any set
A of positive integers is

    1/4 ∑_{m ≤ X^(3/4), m ∈ A} ((m+1)^(4/3) − m^(4/3))
        + O(X^(5/6)).

The implied constant is independent of A. In particular A may
select fibers by the sign of their discrepancy. The absolute
value is taken before the dyadic sum in the first estimate.

## Proof

For odd n, the exact nested identity
floor(sqrt(floor(n^(3/2)))) = floor(n^(3/4)) follows by testing
whether each side is at least an integer m. Both tests are equivalent
to n³ ≥ m⁴. Thus when the first image is even, the second image is
exactly the fiber index. With n = 2j+1, define
f(j) = (2j+1)^(3/2)/2. The first image has even parity precisely
when the fractional part of f(j) lies in [0,1/2).

Fix M ≤ m < 2M, and let Sₘ(h) be the sum of exp(2πi h f(j)) over
the odd starts in fiber m. Each fiber has length O(M^(1/3)) in j.
Write θₘ = (3h/2)m^(2/3) and dₘ for its distance to the nearest
integer. Throughout the real j interval of this fiber,
( hf )′ differs from θₘ by O(h M^(−1/3)), and
( hf )″ is positive and comparable to h M^(−2/3). These follow
directly from n being between m^(4/3) and (m+1)^(4/3).

For 0 < t ≤ 1/2, the number of m for which dₘ ≤ t is
O(tM + h M^(2/3)). The function (3h/2)m^(2/3) is increasing,
meets O(h M^(2/3)) neighborhoods of integers of radius t,
and has derivative comparable to h M^(−1/3). Each neighborhood
therefore contains O(1 + t M^(1/3)/h) integer arguments.

Let Δ be a sufficiently large constant times h M^(−1/3),
and restrict 1 ≤ h ≤ M^(2/9). For large M, Δ is below 1/4.

- If dₘ > 2Δ, the monotone derivative of hf stays at distance at
  least dₘ/2 from all integers. The first derivative estimate
  bounds |Sₘ(h)| by O(1/dₘ). Grouping the dₘ dyadically and applying
  the neighborhood count gives O(M log M + h M^(2/3)/Δ)
  for the sum over these m, which is O(M log M).
- Otherwise there are O(h M^(2/3)) possible m. The second derivative
  estimate gives |Sₘ(h)| = O(√h + M^(1/3)/√h)
  = O(M^(1/3)/√h) on each. The sum over these m is O(M √h).

Use the one-dimensional Erdős–Turán inequality in each fiber,
then sum over m. With frequency cutoff H one obtains

    ∑ |Gₘ − Hₘ/2|
       ≪ M^(4/3)/H + M log(M) log(2H) + M √H.

Taking H = floor(M^(2/9)) gives O(M^(10/9)). The first and second
derivative estimates are the standard Kusmin–Landau and van der
Corput estimates. [Graham and Kolesnik, Chapter 2](https://assets.cambridge.org/97805213/39278/excerpt/9780521339278_excerpt.pdf) ·
[Erdős–Turán–Koksma inequality, Eq. 2.1](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/2217-02.pdf#page=2)

Summing the dyadic bound to X^(3/4) costs O(X^(5/6)).
Each Hₘ differs from half the real fiber width by O(1), contributing
O(X^(3/4)). Truncating the final fiber at X costs O(X^(1/4)+1).
This proves the stated estimate for every A.

## A class of longer parity words

If A has count dY + O(Y^(1−δ)) for 0 < δ ≤ 1, partial summation
against the fiber widths yields two prefix rules. Prepending E
to membership in A changes density to d/2 and the saving to
min(1/2, δ/2). Prepending OE changes density to d/4 and the
saving to min(1/6, 3δ/4). The even rule uses the width
(m+1)²−m² of the square-root fiber and one-half of its integers.
The OE rule uses the estimate above. In general the width
(m+1)^p−m^p turns the target count error at scale X^(1/p)
into O(X^(1−δ/p)).

The word OO has density 1/4 with saving 1/6, by subtracting OE
from the odd starts. The empty word and O have exact linear counts
up to O(1). Combining these facts, any fixed concatenation of blocks E
and OE, followed optionally by a terminal O or OO, has density
2^(−length) with a positive power saving. For instance OEOEOO has
density 1/64. The proof recomputes each block from its actual
integer image and preserves the intermediate floors.

## Prior estimates and replay

Cochin's OE poor-fiber theorem bounds the number of fibers with
|Gₘ/Hₘ−1/2| ≥ η by O(M^(2/3)/η²) above a threshold proportional
to η^(−6). Integrating that bound from η on the order of
M^(−1/6), and using the trivial count below it, gives
O(M^(7/6)) for the absolute discrepancy sum. The result here
improves this to O(M^(10/9)) by treating near-integer derivatives
with a separate second derivative estimate. It concerns the OE
fiber statistic. Cochin's longer-block and fate-contagion results
address different estimates. [Cochin, Fate Contagion, Theorem 5.16](https://doi.org/10.5281/zenodo.22678164) ·
[Cochin, Five-Step Descent Certificates](https://doi.org/10.5281/zenodo.22946276)

Run `python3 verify.py` to reproduce the finite checks with exact
integer square roots and cubed boundary comparisons. The replay
checks the nested identity in four dyadic ranges, computes the
two adversarial signed discrepancies, and tabulates 23 supported
seven-letter words. These data are separate from the analytic proof.
The estimates for fixed words leave arbitrary parity sequences
and universal termination open.

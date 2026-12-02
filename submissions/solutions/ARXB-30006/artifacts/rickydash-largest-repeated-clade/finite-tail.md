# Certified quantiles of the largest repeated clade in large finite trees

At 1,000 leaves the median largest repeated clade has 8 leaves when child order is retained and 11 when it is forgotten. The 99th percentiles are 11 and 15 leaves. These statements follow from deterministic probability inequalities for the critical beta-splitting model. The calculation uses four factorial moments of single-size clade counts. The count-vector recursion for the full finite distribution previously reached 100 leaves. [Full finite law](./finite-maximum.md) · [Tail and quantile certificates](./finite-tail.json)

A conditional calculation settles the remaining unordered median at 10,000 leaves. It equals 16. [Finite conditional error and median proof](./finite-mixture.md)

## Model and result

A rooted full binary tree of size $s$ splits into independent children of sizes $i,s-i$ with probability $s/[2H_{s-1}i(s-i)]$. Sizes count leaves. Remove labels and edge lengths, then either retain or forget child order at every split. Let $R_n$ denote the size of the largest shape present twice within a single $n$-leaf tree. Define the $p$-quantile as the least integer $k$ with $\Pr(R_n\le k)\ge p$. [Aldous and Janson, Problem 7(ii)](https://arxiv.org/html/2303.02529v3#S4.SS6) · [Brandenberger, Chin and Mossel](https://arxiv.org/abs/2609.24973) · [Existing repeated-clade submission](https://github.com/Okidoki9903/unsolved-science/pull/3951)

| Leaves | Child order | Median | 90th | 95th | 99th | 99.9th |
|---:|---|---:|---:|---:|---:|---:|
| 100 | Ordered | 5 | 6 | 7 | 8 | 9 |
| 100 | Unordered | 1–7 | 8 | 9 | 10–11 | 13 |
| 1000 | Ordered | 8 | 9 | 10 | 11 | 12 |
| 1000 | Unordered | 11 | 13 | 14 | 15 | 18 |
| 10000 | Ordered | 11 | 12 | 13 | 14 | 16 |
| 10000 | Unordered | 15–16 | 18 | 18 | 20 | 23 |

A single integer in the table is the exact model quantile established by the bounds. For example, at 1,000 leaves and unordered children the lower bound for $\Pr(R_n\ge11)$ exceeds 0.50026, while the upper bound for $\Pr(R_n\ge12)$ is below 0.42652. This certifies the median despite the narrow margin at 11. The two sets of thresholds use all consecutive sizes from 7–16 and 10–22 at 1,000 leaves and 10–20 and 14–28 at 10,000. The 100-leaf control uses 4–14 and 6–18. The certificate retains wide bounds as well as narrow ones.

## Counting threshold collisions

Fix $m\ge2$. A clade is minimal at $m$ if its size is at least $m$ and both children have fewer than $m$ leaves. These clades are disjoint. A repeated larger clade contains matching minimal descendants under its isomorphism, so $R_n\ge m$ exactly when some two minimal clades have equal shape. Write $W$ for the number of those matching unordered *pairs*, $J=[m,\min(2m-2,\lfloor n/2\rfloor)]\cap\mathbb Z$, and
\[
 a_{jr}=\sum_{\substack{|t|=j\\ t\ \mathrm{minimal\ at}\ m}}p_j(t)^r,\qquad
 b_{jr}=\mathbb E\binom{N_{n,j}}r.
\]
Here $p_j(t)$ is the unconditional probability of a $j$-leaf shape, and $N_{n,j}$ counts all clades of size $j$. In particular $a_{jr}$ includes the probability of passing the root split test. The finite-law proof gives the ordered and unordered power-sum recurrences and a Lean proof of the threshold equivalence. [Threshold equivalence and root power sums](./finite-maximum.md)

At any specified disjoint collection of node addresses, conditioning on their existence and sizes requires only the splits of their strict ancestors. The clade interiors are then independent. Summing over the disjoint choices and using the fact that equal-size nodes never nest gives
\[
 \mu=\mathbb EW=\sum_{j\in J} b_{j2} a_{j2}.
\]
For $\mathbb E\binom W2$, first consider two distinct pair events of one size. Shared vertices select three equal minimal shapes, with three choices for the two edges. Disjoint vertices select four clades and one of their three pairings. Their total contribution is
\[
 B_{\rm same}=\sum_{j\in J}\{3 b_{j3}a_{j3}+3 b_{j4}a_{j2}^2\}.
\]
For two different sizes $j,k$ the four selected clades must be disjoint. Let $C_{jk}$ be the expected number of potential configurations of two size-$j$ and two size-$k$ nodes with this disjointness property, before looking at their shapes. The cross-size contribution is exactly $\sum_{j<k}C_{jk}a_{j2}a_{k2}$. This uses disjointness *before* factoring the shape probabilities. Counting nested candidates as independent pairs would invalidate that step.

Put $X_j=\binom{N_{n,j}}2$, so $C_{jk}\le\mathbb E X_jX_k$. The variance $\sigma_j^2=b_{j2}+6b_{j3}+6b_{j4}-b_{j2}^2$ follows by expanding $X_j^2$. Cauchy–Schwarz on the centered variables gives the computable upper bound
\[
 \mathbb E\binom W2\le B=B_{\rm same}+
 \sum_{j<k}a_{j2}a_{k2}\bigl(b_{j2}b_{k2}+\sigma_j\sigma_k\bigr).
\]

For $h\ge1$ integral and any nonnegative integer $w$,
\[
 2hw-w(w-1)\ \le\ h(h+1)\mathbf 1_{\{w>0\}}.
\]
Both sides vanish at zero. For positive $w$ the slack is $(w-h)(w-h-1)\ge0$. Averaging and using $\mathbf 1_{\{W>0\}}\le W$ gives
\[
 \boxed{\displaystyle
   \max\left(0,\frac{2(h\mu-B)}{h(h+1)}\right)\le
    \Pr(R_n\ge m)\le \min(1,\mu).}
\]
This uses the classical two-moment union inequality. The model-specific work is obtaining useful computable moments despite nesting in the original tree. With a lower enclosure for $\mu$ and an upper enclosure for $B$, choose the maximizing integer $h=\max(1,\lceil2B/\mu\rceil)$ when $\mu>0$. The sign of the difference of consecutive lower bounds is the sign of $2B-h\mu$. With $\mu=0$ the event has probability zero. [Dawson and Sankoff](https://doi.org/10.1090/S0002-9939-1967-0211424-0) · [Lean proof of the finite probability inequalities](./TailBounds.lean)

## Computing and checking the moments

For a fixed target $j$ write $x_{s,r}=\mathbb E\binom{N_{s,j}}r/s$ for $s\ge1$ and $1\le r\le4$. Set $x_{0,r}=0$. Every entry with $s<rj$ vanishes. The one-clade initial value is $x_{j,1}=1/j$. Otherwise conditioning on the root split and applying the binomial identity for the sum of the two child counts gives
\[
 2H_{s-1}x_{s,r}
 =2\sum_{i=1}^{s-1}\frac{x_{i,r}}{s-i}
   +\sum_{a=1}^{r-1}\sum_{i=1}^{s-1}x_{i,a}x_{s-i,r-a}.
\]
All terms are nonnegative. The order-$r$ forcing from lower orders is a sum of polynomial products. Within an order, a divide-and-conquer evaluation solves the earlier half of the sizes, contributes that part of the linear sum to the later half and then solves the later half. Every pair of distinct indices $i<s$ crosses one such split. The direct recurrence takes $O(m n^2+m^2)$ arithmetic operations for one threshold because $r\le4$ and $|J|\le m-1$. Adjacent thresholds reuse the same single-size moment tables.

The primary program bounds the moments above and below on an integer grid of $10^{-36}$. It multiplies polynomials with nonnegative integer coefficients by packing them in a binary base larger than every output coefficient. Division rounds out. The verifier tests each proposed endpoint as a subsolution or supersolution of the displayed recurrence. It independently bounds harmonic coefficients on a $10^{-46}$ grid and recomputes each full convolution as an exact decimal product, trapping inexact arithmetic. Positivity and induction on order and size then certify the endpoints regardless of how the candidates were obtained. The verifier computes root-restricted shape power sums by subtraction from the full sums. It aggregates the cross-size terms by a square-minus-diagonal identity and derives quantile intervals from the published outward probability bounds. [Bound calculation](./finite_tail.py) · [Independent residual and probability checks](./verify_finite_tail.py)

The independent check passed 3,597,228 factorial-moment endpoint tests, all 73 tail brackets and all 30 quantile intervals. Twenty-seven of the 30 quantiles have a single possible value. The 24 threshold brackets at 100 leaves were also compared with the separately certified full distribution. Exhaustive enumeration of 10,928 small trees verified 52 cases for the expected pair count, second-moment upper bound and event probability, including a case with simultaneous collisions at different sizes. The Lean compiler, independent kernel and axiom audit passed on 38 declarations. [Verification output](./finite-tail-verification.json)

## Reproduction and limits

Run from this artifact directory with standard-library Python 3.10 or later. The default run covers 100, 1,000 and 10,000 leaves. The smaller panels can be run separately with `--hosts 100 1000`.

~~~sh
python finite_tail.py > replay-tail.json
cmp replay-tail.json finite-tail.json
python verify_finite_tail.py replay-tail.json > replay-tail-verification.json
cmp replay-tail-verification.json finite-tail-verification.json
~~~

From the repository root, the additional core inequality and factorial identity can be checked with Lean 4.36.0.

~~~sh
python tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/ARXB-30006/artifacts/rickydash-largest-repeated-clade/TailBounds.lean
~~~

These are finite, deterministic bounds for the stated random tree law. The covariance bound can include incompatible configurations across different sizes. The 100-leaf control, whose full distribution is known, illustrates the resulting loss of precision. Thresholds yielding a quantile interval require more information to pin down that quantile. The calculation provides selected quantiles and tail intervals at the two larger hosts. Their full distributions have yet to be evaluated. It uses no fossil, molecular or other observed tree data.

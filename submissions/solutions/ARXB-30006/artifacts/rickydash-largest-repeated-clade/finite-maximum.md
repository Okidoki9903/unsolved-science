# Exact finite distribution of the largest repeated clade

In a 100-leaf critical beta-splitting tree, the median size of the largest repeated clade is **5 leaves with ordered children and 7 with unordered children**. The Poisson approximation using exact expected pair counts has total variation error 0.04107945 and 0.07392075, respectively. This finite calculation follows from an exact recursion for all host sizes. It takes $\exp(O(\sqrt n))$ arithmetic operations for the entire distribution and avoids enumerating the host trees. [Finite probability tables](./finite-maximum.json) · [Previous asymptotic maximum law](./maximum-law.md)

A four-moment extension certifies quantiles at 1,000 and 10,000 leaves. [Large finite hosts](./finite-tail.md)

## Model and question

A clade consists of a vertex and all of its descendants. A binary tree with $n$ leaves splits into children of sizes $i,n-i$ with probability $q_n(i)=n/[2H_{n-1}i(n-i)]$ for $1\le i<n$. Given the split sizes, the two child trees are independent with the corresponding laws. We erase leaf labels and edge lengths. In the plane convention the two children keep their order. In the unordered convention a swap at any vertex preserves shape. Let $R_n$ be the largest leaf count of any shape appearing at two distinct vertices. For $n\ge2$ there are always repeated leaves and $1\le R_n\le\lfloor n/2\rfloor$. Put $R_1=0$. [Aldous and Janson, Problem 7(ii)](https://arxiv.org/html/2303.02529v3#S4.SS6) · [Brandenberger, Chin and Mossel](https://arxiv.org/abs/2609.24973)

The existing total variation theorem gives a vanishing asymptotic error for two explicit Poisson maxima. Its enumeration checked exact finite examples at small host sizes. Here we determine the true finite distribution recursively and compare it with those two approximations at specified hosts. The literature on repeated fringe subtrees also treats other random tree laws and repetition counts. [Existing PR #3951](https://github.com/Okidoki9903/unsolved-science/pull/3951) · [Ralaivaosaona and Wagner](https://doi.org/10.1137/1.9781611973761.7) · [Seelbach Benkner and Wagner](https://arxiv.org/abs/2003.03323)

## A deterministic threshold identity

Fix $m\ge2$. Call a clade *minimal at threshold $m$* when it has at least $m$ leaves and both its children have fewer than $m$. Its size lies between $m$ and $2m-2$. These clades are pairwise disjoint. Every proper descendant of a minimal clade has fewer than $m$ leaves.

**Theorem.** $R_n\ge m$ if and only if two clades minimal at threshold $m$ have the same shape.

For the forward direction, choose two matching clades of size at least $m$. They are disjoint because a strict descendant has fewer leaves. Descend within the first until the current clade is minimal at $m$. An isomorphism between the two original clades takes this descendant to a matching clade in the other one. It preserves both child sizes, up to their order, so the image is also minimal. The converse follows from the size of a minimal clade. This includes thresholds at which many nested repeats occur. The Lean theorem `threshold_iff` proves both directions for order-preserving isomorphisms and for isomorphisms allowing independent child swaps. The theorem `antichain` proves the non-nesting property. [Lean proof](./ThresholdAntichain.lean)

## Computing the threshold probability

For size $j$, write $A_j$ for the minimal shapes at this threshold. Let $p_j(t)$ be the unconditional shape probability and $a_j=\sum_{t\in A_j}p_j(t)$. Thus $a_j$ is the probability that both root children have size less than $m$. Given a minimal $j$-clade its shape probability is $\pi_j(t)=p_j(t)/a_j$.

Expose each split only while the node is large enough to contain a minimal clade. At a split first learn whether both children have fewer than $m$ leaves. If so, record its root size and leave its split unobserved. Otherwise reveal the child sizes and continue in each child of size at least $m$. Conditional on this exposed tree, the recorded clades are independent with the corresponding laws $\pi_j$. This follows inductively from child independence, since the stopping test at each recorded root only conditions its own split. The probability of avoiding all collisions therefore depends on the exposed tree only through the counts $K_j$ of its recorded sizes.

Let $G_l(\mathbf z)=\mathbb E\prod_j z_j^{K_j}$ for an $l$-leaf host. It equals 1 below $m$. For $l\ge m$, average over its ordered splits. A split with both children below $m$ contributes $z_l$. Every other split contributes $G_iG_{l-i}$. Variables for sizes above $n/2$ may be set to 1 because those sizes cannot repeat. In particular
\[
 G_l=\sum_{i=1}^{l-1}q_l(i)G_iG_{l-i}+a_l(z_l-1),
\]
where $a_l=0$ outside $[m,2m-2]$.

For $k$ independent terminal shapes of size $j$, the probability they are all distinct is
\[
 d_j(k)=k![z^k]\prod_{t\in A_j}(1+\pi_j(t)z).
\]
This counts the ordered choices of distinct shapes and gives $d_j(0)=d_j(1)=1$. The desired distribution is exactly
\[
 \boxed{\displaystyle \Pr(R_n<m)=\sum_{\mathbf k}[\mathbf z^{\mathbf k}]G_n(\mathbf z)
                                  \prod_j d_j(k_j).}
\]
Differences of consecutive threshold probabilities recover every mass. For a single leaf and thresholds outside the possible range use the deterministic support above.

The computation uses the power sums of $\pi_j$ and Newton's identities. For clarity, for a split into unequal child sizes $i<l-i$ with one-orientation probability $q=q_l(i)$, the contribution to the unconditional order-$r$ sum is $2q^r S_i(r)S_{l-i}(r)$ in plane trees and $(2q)^r S_i(r)S_{l-i}(r)$ in unordered trees. Here $S_i(r)=\sum_t p_i(t)^r$. For a balanced split with child size $i$, the respective contributions are $q^rS_i(r)^2$ and
\[
 q^r\{2^{r-1}S_i(r)^2-(2^{r-1}-1)S_i(2r)\}.
\]
The last subtraction corrects for identical unordered children. Sum only eligible root splits for $A_j$, then divide by $a_j^r$ to normalize. Full child power sums retain all splits. Thus individual shapes at large sizes need never be listed.

Every count vector in a coefficient table satisfies $\sum_j j k_j\le n$. The number of such vectors is at most the number of integer partitions of sizes at most $n$. An elementary bound follows on weighting each part $j$ by $\exp(-j/\sqrt n)$. The logarithm of the resulting bound is at most
\[
 \sqrt n+\sum_{r\ge1}\frac{1}{r(e^{r/\sqrt n}-1)}
 \le (1+\pi^2/6)\sqrt n.
\]
A coefficient convolution costs at most the square of this number up to polynomial factors. There are polynomially many splits and thresholds. The needed child moment indices satisfy $jr\le n$, including the doubled order for a balanced split. These observations prove the arithmetic-operation bound for the rational distribution. This bound counts rational arithmetic operations. The reported runs use integer enclosures to control their bit precision.

## Independent calculation and finite errors

The first calculation convolves probabilities for the actual terminal count vector. It rounds nonnegative coefficients down on a decimal grid and charges all missing mass to the upper endpoint. Exact rational Newton sums provide the conditional distinctness probabilities. The second calculation uses a different polynomial basis. Its coefficients are the expected numbers of ways to *select* a subcollection of the terminal clades. In this basis the recursion for $P_l(\mathbf x)=G_l(1+\mathbf x)$ adds $a_l x_l$ at the root. The functional applied to a monomial $x_j^k$ must be the signed forward difference $D_j(k)=\Delta^k d_j(0)$, since $d_j(h)=\sum_k\binom hkD_j(k)$. The exponential generating function of these weights is
\[
 \sum_{k\ge0}D_j(k)z^k/k!=e^{-z}\prod_{t\in A_j}(1+\pi_j(t)z).
\]
The coefficient of degree one vanishes. The verifier computes the restricted moments by subtracting all forbidden split sizes from the full power sum. It derives split weights from the common denominator of $1,1/2,\ldots,1/(l-1)$. Evaluating $P_l$ separately at all variables one bounds the lost coefficient mass. Each missing monomial has absolute functional value at most $2^{\lfloor n/m\rfloor}$ by the binomial formula. This accounts for cancellation and rounding in the signed calculation. [Count-vector implementation](./finite_maximum.py) · [Independent selection-polynomial implementation](./verify_finite_maximum.py)

For the Poisson comparisons put $N_{n,j}$ for the number of all size-$j$ clades and use rates $v_j=(\mathbb E N_{n,j})^2S_j(2)/2$ or $v_j=\mathbb E\binom{N_{n,j}}2S_j(2)$. The Poisson CDF at $m$ is $\exp(-\sum_{j\ge m}v_j)$. The first calculation obtains count moments by combining child means and child pair counts. The verifier propagates means from the root downward and assigns each unordered pair to its unique lowest common ancestor. At a split it counts pairs with one member in each child. The first implementation encloses the correctly rounded decimal exponential. The verifier encloses it by alternating rational bounds followed by repeated squaring. Total variation is one half of the sum of absolute differences of all masses, including possible values outside the support of the true maximum.

| Leaves | Child order | Median $R_n$ | TV, squared mean | TV, expected pair count |
|---:|---|---:|---:|---:|
| 32 | Ordered | 4 | 0.11374497 | 0.03318660 |
| 32 | Unordered | 4 | 0.17757726 | 0.06862293 |
| 64 | Ordered | 4 | 0.08380768 | 0.03700728 |
| 64 | Unordered | 6 | 0.13559711 | 0.07409118 |
| 100 | Ordered | 5 | 0.06534244 | 0.04107945 |
| 100 | Unordered | 7 | 0.11912485 | 0.07392075 |

The two calculations agree on all 190 nontrivial threshold enclosures and all 12 total variation enclosures. Every independent interval is narrower than $8.5\times 10^{-50}$. Direct enumeration of 10,928 small trees verified 180 additional exact threshold probabilities. The Lean compiler, kernel replay and axiom audit passed on 90 declarations in the structural proof module. [Independent verification output](./finite-maximum-verification.json)

The expected-pair version is closer in all six comparisons. Its ordered error increases across these three host sizes, even though the large-$n$ theorem gives convergence to zero. At 100 leaves the probabilities of $R_n<7$ are 0.94192670 ordered and 0.48304955 unordered. The machine-readable table gives outward endpoints for every threshold and both errors. [Probability and error intervals](./finite-maximum.json)

## Reproduction and scope

From this artifact directory run standard-library Python 3.10 or later.

~~~sh
python finite_maximum.py > replay.json
cmp replay.json finite-maximum.json
python verify_finite_maximum.py replay.json > verification.json
cmp verification.json finite-maximum-verification.json
~~~

For other hosts, pass `--hosts 48 72`. The primary calculation also accepts `--places` for internal precision and `--digits` for the reported endpoints. From the repository root, check the structural theorem with Lean 4.36.0.

~~~sh
python tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/ARXB-30006/artifacts/rickydash-largest-repeated-clade/ThresholdAntichain.lean
~~~

The elementary conditional independence argument, computational identity and complexity bound are written proofs. Lean covers the deterministic tree equivalence. The numerical errors apply to these hosts and this model. They give neither a simple finite error formula in $n$ nor a closed centering of the maximum. The exact procedure can become costly as the number of possible vectors grows. This idealized tree calculation uses no observed evolutionary trees.

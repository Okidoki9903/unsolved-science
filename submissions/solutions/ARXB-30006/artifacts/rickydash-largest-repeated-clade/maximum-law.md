# A computable law for the largest repeated clade at all thresholds

Let $R_n$ be the maximum number of leaves in two distinct clades of matching shape within one critical beta-splitting tree. For either ordered or unordered shapes there is a sequence of **explicit discrete laws approximating the entire distribution of $R_n$ in total variation**. The approximation applies along all tree sizes, including at thresholds with a large jump in their collision intensity. It gives a probability for every subset of possible maximum sizes, with a common asymptotic error. [Aldous and Janson, Open Problem 7(ii)](https://arxiv.org/html/2303.02529v3#S4.SS6) · [Brandenberger, Chin and Mossel, Theorem 1.2 and Lemma 3.1](https://arxiv.org/html/2609.24973v1#S3) · [Previous result for a restricted critical window](./windows.md)

The exact finite distribution is now computable from threshold-minimal clades. Two independent implementations certify the full law and both Poisson errors at 32, 64 and 100 leaves. [Finite distribution, proof and replay](./finite-maximum.md)

At 1,000 and 10,000 leaves, finite threshold certificates and a bound for omitted intensities give numerical error intervals for both laws defined below. [Finite total variation bounds](./finite-tv.md)

Both approximations have full-law error $O((\log\log n)^{-2})$ with a matching subsequential lower bound. [Rate and obstruction](./nested-pairs.md)

## Statement

Write $N_{n,j}$ for the number of $j$-leaf clades, $M_{n,j}=\mathbb E N_{n,j}$, and $S_j$ for the probability that two independently drawn $j$-leaf trees have the same shape under the chosen convention. Let $Y_j$ count actual matching pairs in the $n$-leaf tree. Either of the following deterministic intensities gives the theorem:
$$\lambda_j=\tfrac12 M_{n,j}^2 S_j,\qquad
  \widehat\lambda_j=\mathbb E\binom{N_{n,j}}{2}S_j=\mathbb E Y_j. \tag{1}$$

For one choice $v=(v_1,\ldots,v_n)$ from (1), draw independent $Z_j\sim\operatorname{Pois}(v_j)$ and let $R_n^*(v)=\max\{j:Z_j>0\}$, with the empty maximum equal to zero. Then
$$d_{\rm TV}\bigl(\mathcal L(R_n),\mathcal L(R_n^*(v))\bigr)\ \longrightarrow\ 0. \tag{2}$$

In particular the maximum error over **all integer thresholds** $m$ in the formula
$$\mathbb P(R_n<m)=\exp\biggl(-\sum_{j=m}^n v_j\biggr)+o(1),\qquad 1\le m\le n+1, \tag{3}$$
tends to zero. Total variation also controls nonconsecutive sets of sizes. The two choices of intensity need not give equally good finite approximations.

Let $\rho=\lim S_j^{1/j}$, $L=\log(1/\rho)>0$ and $b=2\log n/L$. For each fixed $1\le p<\infty$ and $\varepsilon>0$,
$$\|R_n-b\|_{L^p}=o(b^\varepsilon). \tag{4}$$
The following one-sided bound shows in which direction the maximum separates from its first-order center:
$$R_n-\left(b-\frac2L\log b+\frac4L\log\log b\right)
   \ \longrightarrow\ -\infty\quad\text{in probability}. \tag{5}$$
These results approximate the distribution via finite tree probabilities. A closed second-order centering and a fixed limiting fluctuation law remain open.

## Inputs and localization

The preceding [neighboring-size result](./windows.md) applies to a band $I=[m,m+d]$ with $m\to\infty$, $m+d=n^{o(1)}$, $\log(d+1)=o(\log m)$ and bounded $\sum_{j\in I}\lambda_j$. On that band the vector $(Y_j)$ approaches independent Poisson counts of means $\lambda_j$ in total variation. Cutting the tree above the band and controlling the repeats lost below that cut were essential there. We use the joint result as proved.

Lemma 3.1 of the primary extremal-subtrees paper and its proof give $M_{n,j}=\Theta(n\log j/j^2)$ and $\operatorname{Var}(N_{n,j})=O(n)$ on increasing subpolynomial sizes used below. The constants apply uniformly to the bands considered, since otherwise a sequence of violating indices would itself have the required size range. Given the size-$j$ clade locations, their shapes are independent with the $j$-leaf law. For $k$ such draws the probability of no equal pair is at most $4/(k^2 S_j)+4/(k\sqrt{S_j})$ when $k\ge2$. [Primary count and conditional law](https://arxiv.org/html/2609.24973v1#S3) · [Direct variance bound for collisions](./proof.md)

Two results about individual coefficients are needed. First, $\log S_j=-Lj+o(j^\varepsilon)$ for every fixed $\varepsilon>0$. Second, $S_j=o(j^2H_j^2\rho^j)$, where $H_j$ is the harmonic number. The second statement follows from the vanishing individual jumps of the normalized positive cumulative measure. [Every-size collision bound, Eq. (1)](https://github.com/RickyDash/unsolved-science/blob/0eabe491d6de804db7c316f0b37c55b09cdbec5e/submissions/solutions/ARXB-30006/artifacts/rickydash-shape-collision-rate/finite-size.md) · [Vanishing jumps, Eq. (4)](https://github.com/RickyDash/unsolved-science/blob/8804047b7fba79bb120cf4cc3dd6cde6cecdbf36/submissions/solutions/ARXB-30006/artifacts/rickydash-averaged-collision-prefactor/fourier.md)

For large $n$ put
$$t=1+\max_{\lfloor b/2\rfloor\le j\le\lceil2b\rceil}|\log S_j+Lj|,
\quad D=\frac{2}{L}\,[t+(\log b)^2],\quad a=\lfloor b-D\rfloor,\quad B=\lceil b+(\log b)^2\rceil.$$
The every-size bound gives $t=o(b^\varepsilon)$ simultaneously for every fixed $\varepsilon>0$. In particular $a\sim B\sim b$, and $B-a=b^{o(1)}$. By (1) and the count estimates,
$$\log\lambda_a \ge 2\log n-La-t-4\log b+O(1)\ge(\log b)^2$$
eventually. Uniform concentration gives $\mathbb P(N_{n,a}<M_{n,a}/2)=O(b^4/n)$. On the complementary event the collision bound for conditionally independent shapes gives $\mathbb P(Y_a=0)\le O(b^4/n)+O(\lambda_a^{-1/2}+\lambda_a^{-1})$ by averaging. This tends to zero faster than every inverse power of $b$. The same conditioning argument applies at any $k\in[a,B]$ with $\lambda_k\to\infty$.

For $u\ge1$ the disjointness bound $N_{n,j}\le n/j$ and the coarse $S_j\le C j^2 H_j^2\rho^j$ give
$$\sum_{j>u}(\widehat\lambda_j+\lambda_j)\le C_\rho n^2 H_{u+1}^2\rho^u. \tag{6}$$
In summing the geometric tail use $H_{u+1+r}\le(r+1)H_{u+1}$. Thus the probability of any actual or independent Poisson mark above $B$ tends to zero. For (4), the portion below $a$ costs at most $b^p\,\mathbb P(Y_a=0)$ in the negative-part $p$th moment of $R_n-b$. Equation (6) at $u=B+r$ bounds the positive-part moment of $(R_n-B)_+$ by $C_{p,\rho}n^2 H_{B+1}^2\rho^B=o(1)$, by summing the tail against polynomial weights in $r$. The width of the remaining band is $o(b^\varepsilon)$ for each $\varepsilon$. This proves (4).

## Removing the threshold restriction

We first use $\lambda_j$ in (1). On every sequence of thresholds $m$ with bounded $\Lambda_m=\sum_{j=m}^n\lambda_j$, the entire upper vector $(Y_j)_{j\ge m}$ has total variation distance $o(1)$ from independent Poisson counts of these means. Indeed $\lambda_a\to\infty$ forces $m>a$ eventually. If $m\le B$, the interval $[m,B]$ meets the neighboring-size theorem's width and intensity conditions. Above $B$ it costs $o(1)$ in total variation to set all counts to zero under either law, by (6) and Markov's inequality. The same tail argument suffices if $m>B$. This reasoning also gives uniformity under any fixed bound on $\Lambda_m$, by selection of a violating subsequence.

Fix $A>0$ and choose the largest $k$ for which $\Lambda_k\ge A$, so $\Lambda_{k+1}<A$. For sufficiently large $n$ such a $k$ exists and belongs to $[a,B]$. Consider any subsequence of $n$. It has a further subsequence on which $\lambda_k$ is bounded or tends to infinity.

* If $\lambda_k$ stays bounded, then $\Lambda_k$ stays bounded. Couple the vectors at $j\ge k$ so that they agree with probability $1-o(1)$. If they agree and the Poisson vector has any positive count, their full maxima agree. The probability that the Poisson vector is all zero equals $e^{-\Lambda_k}\le e^{-A}$.
* If $\lambda_k\to\infty$, couple the vectors strictly above $k$ using $\Lambda_{k+1}<A$. Both laws have a mark at $k$ with probability tending to one. For the actual tree this follows from the conditional collision estimate at $k$; for the Poisson count its zero probability is $e^{-\lambda_k}$. When the upper vectors agree and both have a mark at $k$, the full maxima agree.

In either coupling one can sample the remaining coordinates conditionally under their respective finite-dimensional laws. This preserves the marginal laws without an independence assumption within the actual tree. The limsup of the total variation distance between the maxima is at most $e^{-A}$. Letting $A\to\infty$ proves (2) for $\lambda$. The argument permits large individual intensity jumps and arbitrary dependence among the smaller real clades.

For the exact-mean convention, on $a\le j\le B$,
$$|\widehat\lambda_j-\lambda_j|=\tfrac12 S_j|\operatorname{Var}(N_{n,j})-M_{n,j}|\le C n S_j.$$
The sum in this band is at most $C n\,b^2 H_B^2\rho^a=n^{-1+o(1)}$, using $b-a=o(b)$ and summing the geometric tail. Above $B$ apply (6). Hence the two independent Poisson fields on $j\ge a$ can be coupled with discrepancy probability at most $\sum_{j\ge a}|\widehat\lambda_j-\lambda_j|=o(1)$ by adding independent Poisson increments. There is a mark at or above $a$ with probability tending to one since $\lambda_a\to\infty$. The maxima for the two choices in (1) therefore agree with probability tending to one. This proves (2) and (3) for both conventions.

## The explicit displacement below the first-order center

Fix any real $x$ and let $u=\lceil b-(2/L)\log b+(4/L)\log\log b+x\rceil$. Uniformly for $u\le j\le\lfloor2b\rfloor$ the count bounds give $\mathbb E\binom{N_{n,j}}2\le C n^2(\log j)^2/j^4$, since $n$ is absorbed by this bound in the stated range. Using the vanishing coefficient bound for $S_j$ gives
$$\sum_{u\le j\le2b}\widehat\lambda_j
=o\!\left(n^2\,\frac{(\log b)^4}{b^2}\rho^u\right)=o(1).$$
Here the prefactor implicit in the little-oh is uniform because the supremum of $S_j/(j^2H_j^2\rho^j)$ over $j\ge u$ tends to zero. The remaining geometric sum is bounded by a constant times $\rho^u$. For $j>2b$ equation (6) gives $o(1)$. Markov's inequality now gives $\mathbb P(R_n\ge u)\to0$ for every fixed $x$, proving (5).

## Computing the law and checking finite cases

The program returns exact rational tail intensities and the associated Poisson CDF at each threshold. It accepts any positive integer leaf count. Exact fraction arithmetic is intended for modest sizes. Run the commands from this artifact directory.

~~~sh
python maximum_law.py --leaves 16 --ordering unordered
python maximum_law.py > replay.json
cmp replay.json maximum-law-checks.json
~~~

To compute the exact-pair intensity for target size $j$, start at parent size $l=j$ with mean count 1 and mean pair count 0, and use zeros below $j$. For $l>j$, condition on the root split $(i,l-i)$. The new mean is the sum of the child means. The new pair count has mean $F_i+F_{l-i}+M_i M_{l-i}$ conditional on this split, where $F_i=\mathbb E\binom{N_{i,j}}2$ and $M_i=\mathbb E N_{i,j}$. Average with the split probabilities. The implementation compares the resulting means with a separate top-down calculation, and compares the pair intensities with enumerated matching pairs.

Across 25,547 ordered or unordered trees counted over 24 finite size/convention cases, direct shape multiplicities and an independent child-intersection calculation agreed on every maximum. Enumeration reproduced all 157 exact pair intensities. There were 314 exact checks of the finite coupling bounds and 314 consistency checks of the Poisson CDF. At ten leaves the actual total variation distances for the squared-mean and exact-pair-mean proxies were 0.1906 and 0.0160 in the ordered convention, and 0.2364 and 0.0122 in the unordered convention. These are finite examples. The theorem gives asymptotic error and supplies no uniform numerical error guarantee at a specified $n$.

The Lean 4.36.0 compiler, independent kernel replay and axiom audit passed on 50 declarations in the combined file. The new finite statements check that agreement above a common occupied threshold implies agreement of the maxima. The probabilistic localization and total variation arguments are written proofs for expert review. [Computing and verification script](./maximum_law.py) · [Exact output](./maximum-law-checks.json) · [Lean certificate](./Birthday.lean)

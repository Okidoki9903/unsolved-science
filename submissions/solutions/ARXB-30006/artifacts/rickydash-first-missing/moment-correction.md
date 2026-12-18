# Finite clade-count moments improve the entire missing-size distribution

In a critical beta-splitting tree with 1,000 leaves and unordered children, the earlier Poisson product approximates the distribution of the first missing fringe-shape size with total variation error about 0.002770. Using the actual mean and variance of the number of clades at each size reduces that error to the interval $[0.000125819,0.000125821]$. The method has a computable correction at every fixed order. The written theorem below gives a total variation rate for both child-order conventions. [Earlier full law](./all-sizes.md) · [Model and Open Problem 7](https://arxiv.org/html/2303.02529v3#S4.SS6) · [Primary first-order result](https://arxiv.org/html/2609.24973v1)

## The corrected law

Let $D_n$ be the least leaf count at which some unlabeled shape does not occur as a fringe clade of the host with $n\ge2$ leaves. Keep either plane or unordered children throughout. For size $j$, let $N=N_{n,j}$ count the clades with $j$ leaves. Write $\mathcal S_j$ for the shape set and $p_u$ for each shape probability. Set
$$
 t=\mathbb E N,\quad
 M_s=\mathbb E\binom Ns,\quad
 c_s=[z^s]\,e^{-tz}\sum_{l=0}^s M_l z^l,\quad
 F_j(t)=\prod_{u\in\mathcal S_j}(1-e^{-tp_u}).
$$
The finite-order raw tail is
$$
 B_{n,R}(j)=\sum_{s=0}^R c_s F_j^{(s)}(t).
$$
Derivatives act on the intensity argument of $F_j$. In particular $c_0=1$, $c_1=0$, and $c_2=(\operatorname{Var}N-t)/2$. The first nontrivial correction is therefore $F_j(t)+(\operatorname{Var}N-t)F_j''(t)/2$. It requires only the first two clade-count moments. Finite-order corrections of this kind belong to classical Poisson–Charlier approximation. The tree-specific work here establishes concentration of the random count, bounds high differences of full coverage as the shape spectrum grows, and transfers the expansion to the entire distribution of the first missing size. [Jacquet and Szpankowski](https://www.sciencedirect.com/science/article/pii/S0304397597001679) · [Zacharovas, finite differences and Poisson–Charlier approximation](https://arxiv.org/abs/2511.14324)

To obtain a probability law even at small $n$, set $\widehat T_{n,R}(0)=\widehat T_{n,R}(1)=\widehat T_{n,R}(2)=1$. Starting at $j=3$, clip each raw tail to $[0,1]$ and take its minimum with the preceding fitted tail. At the first $j$ with $|\mathcal S_j|>\lfloor n/j\rfloor$, set this and all later tails to zero. This boundary is exact for the host, because equal-sized clades are disjoint and complete coverage at any size implies complete coverage below it. The fitted law $\widehat Q_{n,R}$ has atoms $\widehat T_{n,R}(j-1)-\widehat T_{n,R}(j)$.

**Theorem.** For every fixed integer $R\ge1$ and either choice of child order,
$$
 d_{\rm TV}\big(\mathcal L(D_n),\widehat Q_{n,R}\big)
 \ \le\ n^{-(R+1)/2+o(1)}.
$$
Thus the mean-and-variance law has error at most $n^{-3/2+o(1)}$. The exponent at order four is $-5/2+o(1)$. The constants and the little-oh term may depend on $R$. The estimate does not justify increasing $R$ with $n$, give an optimal rate at fixed $R$, or guarantee that each additional term improves a particular finite forecast.

## A uniform concentration bound for the number of clades

Write $e_r=\mathbb E N_{r,j}$ for a fixed $j\ge2$, $H_s=\sum_{i=1}^s1/i$, and $\mu_j=H_{j-1}/[\zeta(2)j(j-1)]$. We first show
$$
 |e_r-r\mu_j|\le6 \qquad(r\ge1,\ j\ge2).
$$
For $r\ge 2j$, apply the monotonicity and error bound for $x_r=e_r/r$ in Theorem 1.1(i,ii) of Brandenberger, Chin and Mossel. Here $x_j=1/j$ and its limit is $\mu_j$. Their inequality gives $0\le e_r-r\mu_j\le 2r/[(r-j)\log2]\le4/\log2<6$. If $r<2j$, there is at most one $j$-clade and $r\mu_j<2$ because $j\mu_j\le1$. This proves the uniform claim, including sizes near the root and near the leaves. [Theorem 1.1 and the tagged-leaf normalization](https://arxiv.org/html/2505.24821v3#S1)

Reveal the splits one at a time in a deterministic exploration order of the outstanding subtrees. Given the exploration, the conditional expected final count is the number already counted plus the sum of $e_r$ over the unexposed components. If a component of size $r>j$ splits into $i,r-i$, the change is $e_i+e_{r-i}-e_r$. The three linear terms cancel, so its absolute value is at most 18. For $r\le j$, revealing the split changes no conditional expectation because the count in that component is already determined by its size. There are exactly $n-1$ splits. The bounded-difference martingale inequality therefore gives
$$
 \Pr\{|N-\mathbb EN|\ge x\}\le2\exp\{-x^2/[648(n-1)]\}\qquad(x>0).
$$
Consequently $\mathbb E|N-t|^s=O_s(n^{s/2})$ for each fixed positive integer $s$, uniformly over $j$. A floor or ceiling applied to $t$ changes this bound only by a constant depending on $s$. For $j=O(\log n/\log\log\log n)$, the finite mean estimate also gives $t=n^{1-o(1)}$ uniformly. The independent Poisson variable $P$ of mean $t$ obeys $\mathbb E|P-t|^s=O_s(n^{s/2})$, for example by integrating its usual Chernoff tail bound, with $t\le n$. [Conditional recursive construction](https://arxiv.org/html/2609.24973v1#S3)

## Higher differences of full coverage

Let $b_m$ denote the probability of having collected all $K$ labels after $m$ independent draws. Conditional on the first $m$ draws, write $A$ for their set of missing labels. Let $V$ be the set of distinct labels among $s$ additional iid draws. For $s\ge1$,
$$
 \Delta^s b_m=\mathbb E\!\left[(-1)^{s+|V|}\mathbf1_{\{A=V\}}\right],
 \qquad
 |\Delta^s b_m|\le\frac{s!K^s}{(m+1)\cdots(m+s)}.                  \tag{1}
$$
To obtain the identity, alternate the event of completion over all subsets of the $s$ extra positions. Its expectation is exactly the forward difference. If a missing label never appears in the extra draws, all terms are zero. If an extra label is already present, terms cancel in pairs according to whether that position is included. In the remaining case $A=V$, an admissible subset intersects every block of positions with a common label. The signed sum over the nonempty subsets of a block of length $d$ is $(-1)^{d+1}$. Multiplication over blocks gives the sign in (1).

For the inequality, fix an ordered tuple of extra labels. If its distinct labels have multiplicities $\alpha_i$ and total probability $p_V$, its contribution in absolute value is at most $\prod_{i\in V}p_i^{\alpha_i}(1-p_V)^m$. The multinomial probability of exactly those multiplicities for the labels in $V$ among $m+s$ draws is at most one. Thus the contribution is at most $\prod_i\alpha_i!/[(m+1)\cdots(m+s)]$. Sum over at most $K^s$ tuples and use $\prod_i\alpha_i!\le s!$. This permits nonuniform, repeated, and extremely small shape probabilities. No lower bound on an individual $p_i$ is required.

## Polynomial matching and the remainder

Stop the tree exploration before splitting any component with $j$ or fewer leaves. Conditional on their locations, the $N$ clades of size $j$ have iid shape labels with probabilities $p_u$. Hence $T_n(j)=\Pr(D_n>j)=\mathbb E b_N$. For an independent Poisson count $P$ at intensity $t$, $F_j(t)=\mathbb E b_P$ by independent Poisson splitting, and differentiating the absolutely convergent series gives $F_j^{(s)}(t)=\mathbb E\Delta^s b_P$. These one-size identities impose no independence between distinct sizes.

The two linear functionals
$$
 f\longmapsto\mathbb E f(N),\qquad
 f\longmapsto\sum_{s=0}^R c_s\,\mathbb E\Delta^s f(P)
$$
agree on polynomials of degree at most $R$. Test on $f(x)=(1+z)^x$ as a formal generating series. Its $s$th forward difference is $z^s(1+z)^x$. The first expectation has coefficients $M_l$, and the second has series $e^{tz}\sum_{s=0}^R c_s z^s$. By definition their coefficients coincide through degree $R$. These coefficients test all binomial polynomials $\binom{x}{l}$ through degree $R$.

For fixed $s$, $|c_s|=O_s(n^{s/2})$. Indeed
$$
 e^{-tz}\mathbb E(1+z)^N
 =\mathbb E\!\left[e^{(N-t)\log(1+z)}\right]\,
     e^{\,t(\log(1+z)-z)}.
$$
At degree $s$ only monomials $(N-t)^u t^v$ with $u+2v\le s$ occur. The uniform moment bound and $t\le n$ give the claim. This estimate controls the size of the signed corrections.

Fix $C>0$, $3\le j\le C\log n/\log\log\log n$, $a=\lfloor t\rfloor$ and define the degree-$R$ Newton polynomial
$$
 L(x)=\sum_{r=0}^R\binom{x-a}{r}\Delta^r b_a.
$$
Here the binomial coefficient is a polynomial even if $x<a$. The differences of $b-L$ of orders $0$ through $R$ vanish at $a$. For $m\ge\lfloor a/2\rfloor$ and $0\le s\le R$, telescoping the $(s+1)$st difference, then the next, through order $R+1$, in either direction from $a$, gives
$$
 |\Delta^s(b-L)(m)|
 \le (|m-a|+R+1)^{R+1-s}
       \sup_{\min(m,a)\le h\le\max(m,a)}|\Delta^{R+1}b_h|.
$$
Each summation uses at most $|m-a|+R+1$ terms. The $(R+1)$st difference of $L$ is zero. By (1), $K\le4^j=n^{o(1)}$ and $a=n^{1-o(1)}$, the supremum is at most $n^{-(R+1)+o(1)}$ uniformly. On $m<\lfloor a/2\rfloor$, the polynomial, its first $R$ differences, and the bounded sequence differences cost at most $O_R((1+n)^R)$. This event has probability $\exp[-n^{1-o(1)}]$ for both $N$ and $P$, by their concentration bounds.

Subtract the two matching polynomial expansions. For the true count, the contribution of $b-L$ is at most $n^{-(R+1)+o(1)}O_R(n^{(R+1)/2})$. For the Poisson term of order $s$, the factor from the centered moment is $O_R(n^{(R+1-s)/2})$ and the coefficient is $O_R(n^{s/2})$. Summing the fixed number of terms and including the negligible exceptional events yields
$$
 \sup_{3\le j\le C\log n/\log\log\log n}
  |T_n(j)-B_{n,R}(j)|\le n^{-(R+1)/2+o(1)}.                       \tag{2}
$$

Clipping and taking successive minima preserve any uniform error $\delta$ against the true monotone tails. Each earlier clipped value is at least $T_n(j)-\delta$, and the current clipped value is at most $T_n(j)+\delta$. At the feasibility cutoff the true tail is zero. To control the rest, take $J=\lceil(R+4)\log n/\log\log\log n\rceil$ for sufficiently large $n$. The $J$-leaf caterpillar has probability $\exp[-(1+o(1))J\log\log J]$ in either convention. Coverage at $J$ requires its presence, with expected count at most $n$ times this probability. Thus $T_n(J)\le n^{-(R+3)+o(1)}$. The fitted mass beyond $J$ is at most $T_n(J)$ plus the error in (2). Each atom through $J$ is the difference of two consecutive tails. Summing their errors over $J=n^{o(1)}$ sizes, then bounding the remaining error by the two tail masses, proves the theorem. [Caterpillar probabilities](./proof.md)

## Computing the required moments

For a fixed target $j$, put $M_{r,l}=\mathbb E\binom{N_{r,j}}l$. Always $M_{r,0}=1$. For $r\le j$, the count is the constant $\mathbf1_{\{r=j\}}$. Above $j$, the independent child counts add, so Vandermonde's identity and the root split law give
$$
 M_{r,l}=\sum_{i=1}^{r-1}\frac{r}{2H_{r-1}i(r-i)}
                 \sum_{b=0}^l M_{i,b}M_{r-i,l-b}.
$$
For one target size this takes $O(R^2n^2)$ arithmetic operations through order $R$. It avoids computing the host count distribution. Divide each row by $r$ to cancel $i(r-i)$ in the recursion. The primary implementation propagates positive lower and upper integer coefficients with scale $2^{106}$, rounding the harmonic divisor in the appropriate direction at every row. It packs the truncated polynomials in an integer base exceeding the maximal sum of raw product coefficients, and checks that bound on every stored row. The coefficient $c_s$ comes from truncated multiplication by $e^{-tz}$. The Taylor coefficients of $F_j$ come from multiplying the truncated series for its single-label factors, using outward rational arithmetic. [Integer moments, correction and calculator](./moment_forecast.py)

## Finite calibration

Total variation is the maximum absolute probability error over events. The first column of estimates uses the older intensity $n\mu_j$. The other four use the exact finite count mean, with the deterministically impossible tail removed and the same clipping rule. The order-zero and order-one forecasts coincide. The table gives approximate errors to six decimals. [Certified intervals and individual order-two atoms](./moment-results.json) · [Previous finite host certificates](./all-sizes-results.json)

| Child order | Leaves | Earlier product | Mean only | Order 2 | Order 3 | Order 4 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Ordered | 256 | 0.012868 | 0.012832 | 0.000544 | 0.001146 | 0.000147 |
| Ordered | 512 | 0.007568 | 0.007629 | 0.000508 | 0.000203 | 0.000044 |
| Ordered | 1,000 | 0.008251 | 0.008225 | 0.000167 | 0.000091 | 0.000002 |
| Unordered | 256 | 0.008987 | 0.009097 | 0.000299 | 0.001636 | 0.000164 |
| Unordered | 512 | 0.016351 | 0.016305 | 0.000525 | 0.000361 | 0.000026 |
| Unordered | 1,000 | 0.002770 | 0.002763 | 0.000126 | 0.000330 | 0.000015 |

Order two improves all six mean-only forecasts. Order three has a larger error than order two in three cases. At 1,000 leaves, the order-four errors lie in $[0.000002346,0.000002349]$ for ordered children and $[0.000015291,0.000015295]$ for unordered children. These checks use the six host and child-order combinations already certified before deriving the correction. There are no fitted parameters.

The primary comparison reuses the saved nine-decimal enclosures for the true finite-law atoms. The independent verifier recomputes the count distribution with separately rounded split probabilities, groups explicitly enumerated shape labels, and evaluates the Charlier coefficients by averaging their three-term recurrence over the count distribution. It recovers the product derivatives via logarithmic derivatives using independently rounded Decimal exponentials. Its 24 full-law error intervals have widths below $10^{-13}$ and fit wholly inside the reported intervals. It also cross-checks the 40 reported order-two atoms. [Independent verification](./verify_moment_calibration.py) · [Verification counts](./moment-independent.json)

The small-tree checker tests 1,728 moment enclosures, 1,728 polynomial matches, 5,040 split increments, 480 signed coverage differences, 1,152 two-sided Newton remainders and 72 Poisson derivatives against exact subset calculations. Lean 4.36.0 checks the general redundant-draw cancellation for mixed differences, the split-increment algebra and bound, and preservation of a uniform error by monotone tail fitting. The independent kernel and axiom checks passed on 26 declarations in this file. Concentration, the asymptotic remainder, and the whole-distribution theorem have written proofs for mathematical review. [Exact checks](./check_moment_identities.py) · [Output](./moment-identities.json) · [Lean source](./MomentCorrection.lean)

From this directory, run the following with standard-library Python 3.10 or later.

~~~sh
python moment_forecast.py unordered 1000 2 --through 8
python check_moment_identities.py
python moment_calibration.py > /tmp/missing-moment-results.json
diff -u moment-results.json /tmp/missing-moment-results.json
python verify_moment_calibration.py
~~~

From the repository root, run the finite Lean check with Lean 4.36.0 available.

~~~sh
python tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/ARXB-30006/artifacts/rickydash-first-missing/MomentCorrection.lean
~~~

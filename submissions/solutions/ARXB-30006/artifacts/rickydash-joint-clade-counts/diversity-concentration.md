# Are diversity fluctuations typical?

Let $D_n$ be the number of distinct internal clade sizes in one discrete critical beta-splitting tree on $n$ leaves. Write $L=\log n$ and $w_n=n^{1/4}/L^{3/4}$. For any deterministic nonnegative $h_n=o(w_n)$,
$$
 \sup_{x\in\mathbb R}\Pr(x\le D_n\le x+h_n)\longrightarrow0,\qquad
 \sup_{k\in\mathbb Z,\,|k|\le h_n}
 d_{\rm TV}\big(\mathcal L(D_n),\mathcal L(D_n+k)\big)\longrightarrow0.       \tag{1}
$$
In particular the largest point probability tends to zero. For every positive integer sequence $m_n=o(w_n)$, the law of $D_n$ modulo $m_n$ converges in total variation to the uniform law on the residues. These statements apply to both child-order conventions.

Together with the [variance bound](./diversity-variance.md), (1) gives
$$
 \frac{\log(1+|D_n-\mathbb ED_n|)}{\log n}\ \xrightarrow{\Pr}\ \frac14 .
                                                                            \tag{2}
$$
For fixed $0<\alpha<\beta<1$, the difference between the $\beta$ and $\alpha$ quantiles of $D_n$ is between $c_{\alpha,\beta}w_n$ and $C_{\alpha,\beta}n^{1/4}L^{3/2}$ for all sufficiently large $n$. Thus typical deviations and interquartile width have the same polynomial exponent as the standard deviation. The precise logarithmic scale and the limiting distribution remain open.

The source survey asks for joint laws of the numbers of clades of each size. The preceding variance lower bound counts switches in expectation. That estimate alone allows the variance to come from rare trees. Here a concentration estimate for switchable clades in a growing band shows how often independent choices actually remain in a conditional tree. We then use elementary fair-coin smoothing. [Aldous and Janson, Open Problem 9](https://arxiv.org/html/2303.02529v3#S4.SS8) · [Variance and local switches](./diversity-variance.md) · [Uniform one- and two-coordinate estimates](./growing-counts.md)

## Counting candidate clades in one tree

Fix a real $K\ge1$ and, for large $n$, set $J=\lceil K\sqrt{nL}\rceil$. Select the even sizes $v\in[J,2J]$. At a selected root call the split into children of sizes $2$ and $v-2$ direct. It has probability $A_v=v/[2(v-2)H_{v-1}]$. Let $X$ count all direct splits at selected roots. Let $M_{u,v}$ be the expected number of size-$v$ clades in a tree of $u$ leaves. For $\phi_v=H_{v-1}/[\zeta(2)v(v-1)]$ and $u>v$ we use the signed bound $0\le M_{u,v}-u\phi_v\le uH_{v-1}/[8v(u-v)]$. Also $M_{v,v}=1$ and $M_{u,v}=0$ for $u<v$. Constants below are absolute, with $n$ sufficiently large for each fixed $K$. On this band $A_v\asymp L^{-1}$ and $M_{n,v}\asymp nL/J^2\asymp K^{-2}$. [Uniform occupation estimate](https://github.com/RickyDash/unsolved-science/blob/be3e550231dd11ebc9f5be669be02800e30e3e20/submissions/solutions/ARXB-30006/artifacts/rickydash-uniform-occupation/proof.md)

The expected number of direct splits below a component with $u$ leaves is $f_u=\sum_v A_v M_{u,v}$. In particular $\mathbb E X\asymp n/J$. Put $\eta=\sum_v A_v\phi_v\asymp1/J$. Then
$$
 \sup_{1\le u\le n}|f_u-u\eta|\le C L.                                      \tag{3}
$$
For $u<J$ the linear term is bounded. When $J\le u\le4J$, the targets $v>u$ cost at most $u\eta=O(1)$ and $v=u$ costs $O(1)$. For $v<u$, the signed bound weighted by $A_v$ costs $O(1/(u-v))$ per target, and the sum is $O(L)$. For $u>4J$, each weighted residual is $O(1/v)$, with total $O(1)$ over the band.

Expose each split in a fixed traversal. The conditional expectation of $X$ is the count already seen plus the sum of the remaining components’ $f_u$. A split $u=i+k$ changes it by its direct indicator plus $f_i+f_k-f_u$. By (3) conservation of leaves cancels the linear terms. The increment is zero for $u<J$ and is at most $C L$ in magnitude otherwise. Orthogonality and the bound $nH_{J-1}/(J-1)$ on the expected number of nodes of size at least $J$ yield
$$
 \operatorname{Var}X\le C n L^3/J,\qquad
 \Pr(X<\tfrac12\mathbb E X)\le C J L^3/n=o_K(1).                            \tag{4}
$$
Here $o_K(1)$ tends to zero as $n$ grows with $K$ fixed. [Large-clade bound](./size-spectrum.md)

## Ensuring that a change affects global diversity

A direct split at size $v$ is usable if there is just one $v$-clade and the rest of the tree contains no size $v-1$ outside this clade. Let $Y$ count direct splits failing either condition. For each $v$ stop exploration at every size-$v$ clade, fully exposing everything outside them. Let $N_v$ count the stopped clades and $N_{v-1}^{\rm out}$ count exterior size-$(v-1)$ occurrences. Conditional on the exposure, each stopped root is direct with probability $A_v$. Consequently
$$
 \mathbb E Y\le\sum_v A_v\big[\mathbb E N_v(N_v-1)
                                  +\mathbb E(N_v N_{v-1})\big].             \tag{5}
$$
Indeed $N_{v-1}^{\rm out}\le N_{v-1}$. A direct root contains no size-$v-1$ descendant. The two-coordinate estimates give
$\operatorname{Var}N_v=M_{n,v}(1+O(L^{-1}))$ and
$|\operatorname{Cov}(N_v,N_{v-1})|\le C\sqrt{M_{n,v}M_{n,v-1}}/L$ uniformly here. Size $v-1$ has the same uniform mean bounds as $v$. Therefore (5) gives $\mathbb E Y\le C(K^{-2}+L^{-1})\mathbb E X$. Markov's inequality and (4) show
$$
 \Pr(X-Y<c n/J)\le C K^{-2}+o_K(1).                                        \tag{6}
$$
Uniformity of $C,c$ in $K$ follows from the uniform two-size bound for targets of ratio at most two and from $H_J/L\to1/2$ for each fixed $K$. [Tree covariance inputs (1)](./growing-counts.md)

Hide the same choices as in the [variance proof](./diversity-variance.md). Either a size-$v$ root has a size-two child, or it sheds two successive single leaves. Keep its $v-2$ subtree and forget which alternative occurred. Conditional on the retained tree these choices are independent. A usable direct split produces a site at a unique size $v$ where the presence of size $v-1$ is determined by that site alone. Let $G$ be the number of such sites visible in the retained tree, counting both possible hidden choices. This is a function of the retained tree and $G\ge X-Y$ on every completion. For each site the probability of the chain is exactly
$$
 \theta_v=\frac{2}{H_{v-2}+2}\asymp L^{-1}.
$$
The $G$ separate presence indicators are conditionally independent of each other and of the contribution of every other size to $D_n$. In particular, an even $v$ is never a size whose presence can be toggled by a different site.

## Smoothing on the integer lattice

For large $n$, $\theta_v\le1/2$. A Bernoulli variable of mean $\theta_v$ can be sampled by activating an independent fair coin with probability $2\theta_v$ and using zero otherwise. On the event $G\ge c n/J$, given the retained tree the number $B$ of activated coins has mean $\mu\ge c n/(JL)$ and variance at most $\mu$. Thus $\Pr(B<\mu/2\mid\text{retained tree})\le4/\mu$. After exposing the activation decisions and the other sites, $D_n$ is an integer offset plus a $\operatorname{Binomial}(B,1/2)$ variable.

The largest mass of this binomial is $2^{-B}\binom B{\lfloor B/2\rfloor}\le C/\sqrt{B+1}$ by the central binomial bound. Its probabilities increase to the mode and then decrease. The sum of the positive differences from its one-step translate is exactly its largest mass. Translating by $k$ costs at most $|k|$ times that amount in total variation, by the triangle inequality. Every real interval of length $h$ contains at most $1+\lfloor h\rfloor$ integers. Both the interval probability and the translate distance are convex under mixing distributions with the same weights. Combining these facts with (6), for $h\ge0$ the two suprema in (1) are each at most
$$
 C K^{-2}+o_K(1)+ C\sqrt K\,\frac{1+h}{w_n}.                                \tag{7}
$$
First let $n\to\infty$ for fixed $K$, then $K\to\infty$. This proves (1). For the residue result add an independent uniform shift from $0,\ldots,m_n-1$. Its reduction modulo $m_n$ is uniform. Mixing the shifts in (1) and projecting to residues bound the original law's distance to uniform by a quantity tending to zero.

Apply the interval estimate around $\mathbb E D_n$ with radius $n^{1/4-\epsilon}$. Chebyshev's inequality with the upper bound on $\operatorname{Var}D_n$ gives the complementary upper bound at radius $n^{1/4+\epsilon}$. This proves (2). For the quantile claim use $q_\alpha=\min\{d:\Pr(D_n\le d)\ge\alpha\}$. The closed interval $[q_\alpha,q_\beta]$ has mass at least $\beta-\alpha$. In (7) choose fixed $K$ large enough, then $h=c_{\alpha,\beta}w_n$ with $c_{\alpha,\beta}$ sufficiently small. That interval cannot contain this mass for all sufficiently large $n$. Chebyshev bounds both fixed quantiles by a constant times the standard deviation on either side of the mean. This gives the claimed upper width.

## Exact small-tree distributions

The primary calculation combines the actual clade-size sets of the two subtrees, using one integer denominator for each host and an integer mask for the union. The independent calculation takes every subset of nonconstant sizes at each reported host and computes its exact avoidance probability. Summing by subset cardinality gives all binomial moments of the number of absent sizes. Binomial inversion uniquely determines its law, and hence the law of $D_n$. The program checks these moments against the independently supplied rational masses. It also calculates each total variation distance a second way by summing the overlap of probability masses.

| Leaves | Distinct size sets | Quartiles of $D_n$ | Modal diversity | Largest atom | TV from a one-step shift | TV from uniform parity |
|---:|---:|---|---:|---:|---:|---:|
| 16 | 3,375 | 8, 8, 9 | 8 | 0.345585 | 0.345585 | 0.005429 |
| 20 | 46,355 | 9, 10, 11 | 10 | 0.300575 | 0.300575 | 0.003599 |
| 24 | 646,317 | 10, 11, 12 | 11 | 0.286090 | 0.286090 | 0.004389 |

The equality of the largest atom and the unit-shift distance holds for the three exact finite laws. A general unimodality theorem for $D_n$ would be a separate claim. The parity distances are nonmonotone at these sizes. All reported probabilities are model quantities, and (7) gives no numerical onset here. The finite checks cover 2,236,416 avoidance subsets and 54 exact binomial moments. [Exact rational laws](./results/diversity-concentration.json) · [Independent checks](./results/diversity-concentration-verification.json)

~~~sh
python -m pip install -r requirements.txt
python diversity_concentration.py > diversity-concentration-replay.json
cmp diversity-concentration-replay.json results/diversity-concentration.json
python verify_diversity_concentration.py diversity-concentration-replay.json > diversity-concentration-check.json
cmp diversity-concentration-check.json results/diversity-concentration-verification.json
~~~

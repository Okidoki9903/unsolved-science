# A full distribution for the smallest missing clade

Let $D_n$ be the smallest leaf count at which some shape fails to occur as a fringe subtree of a critical beta-splitting tree with $n$ leaves. Fix either convention for the order of the children. For each $j$, let $\mathcal S_j$ be its shape set, $p(u)$ the probability of one $j$-leaf tree of shape $u$, and $H_m=\sum_{i=1}^m1/i$. For $n\ge2$ define the tails
$$
 G_n(0)=G_n(1)=G_n(2)=1,\qquad
 G_n(j)=\prod_{u\in\mathcal S_j}(1-e^{-n\mu_jp(u)})\quad(j\ge3),
 \qquad \mu_j=\frac{H_{j-1}}{\zeta(2)j(j-1)}.
$$

**Theorem.** These are the tails of a probability distribution $Q_n$ on the integers. Its mass at $j$ is $G_n(j-1)-G_n(j)$. Under either child-order convention,
$$
 d_{\rm TV}(\mathcal L(D_n),Q_n)\ \le\ n^{-1+o(1)}.
$$
In particular the error is $O_\epsilon(n^{-1+\epsilon})$ for every $\epsilon>0$. The estimate concerns the whole distribution, including probabilities outside the two dominant sizes. The shape probabilities are determined by the critical split recursion. The proof uses the published clade-count moment estimates, the elementary distribution of Poissonized coupons, and a second-difference estimate for coverage at a fixed number of draws. [Model and question](https://arxiv.org/html/2303.02529v3#S4.SS6) · [First-order size theorem](https://arxiv.org/html/2609.24973v1) · [Companion two-point laws](./README.md)

## The product tails define a law

For $j\ge2$ take any $j$-leaf shape and adjoin a leaf at a new root. In the ordered convention place the leaf on the left. This injects the shapes at size $j$ into those at size $j+1$. Each extended shape has probability $g_jp(u)$ with
$$
 g_j=\frac{j+1}{2jH_j}\quad\text{(ordered)},\qquad
 g_j=\frac{j+1}{jH_j}\quad\text{(unordered)}.
$$
The two unequal child sizes allow two orders in the latter calculation. The subset of product factors associated with these extensions gives $G_n(j+1)\le \prod_u(1-e^{-n\mu_{j+1}g_jp(u)})$ for $j\ge3$. In the unordered case $\mu_{j+1}g_j/\mu_j=(j-1)/(jH_{j-1})<1$, and the ordered ratio is half as large. Thus $G_n(j+1)\le G_n(j)$. At $j=2$ this inequality follows directly from $G_n(2)=1$. For fixed $n$, $\mu_j\to0$ and even a single product factor is bounded by $n\mu_j$. Hence the tails decrease to zero. The choice at size two agrees with the true law since every full binary tree with at least two leaves has a cherry.

## Two discrete derivatives for collecting all labels

Suppose iid draws have $K$ distinct labels with positive probabilities $p_i$. Let $b_m$ be the chance that all labels have appeared after $m$ draws, and $s_I(m)$ the chance that exactly the labels in $I$ are missing. Write $\Delta b_m=b_{m+1}-b_m$. The last draw completes the collection exactly when it supplies the single missing label. Conditioning once more gives
$$
 \Delta b_m=\sum_i p_i s_{\{i\}}(m),\qquad
 \Delta^2 b_m=-\sum_i p_i^2s_{\{i\}}(m)
       +2\sum_{i<l}p_ip_l s_{\{i,l\}}(m).                            \tag{1}
$$
Indeed a state missing only $i$ persists with probability $1-p_i$, and a state missing only $i,l$ enters it by drawing $l$. Sum the changes in the probabilities of the one-missing states with weights $p_i$.

For every $m\ge0$ the identities imply
$$
 0\le\Delta b_m\le\frac{K}{m+1},\qquad
 |\Delta^2 b_m|\le\frac{K(K+1)}{(m+1)(m+2)}.                         \tag{2}
$$
For the first inequality, $(m+1)p_i(1-p_i)^m$ is the probability of exactly one $i$ in $m+1$ draws. For the second, $\binom{m+2}{2}p_i^2(1-p_i)^m$ is the probability of exactly two $i$'s. Likewise $(m+1)(m+2)p_ip_l(1-p_i-p_l)^m$ is the probability of exactly one each of $i,l$. All are at most one. Exact absence of a set implies that none of its labels was drawn. Apply this upper bound separately to the two sums in (1). This argument includes unequal probabilities and uses neither a minimum atom size nor an independence assumption on the missing-label indicators.

## Replacing a random sample size with its Poisson counterpart

Let $M$ be a nonnegative integer count, sampled independently of the labels, and fix an integer $a\ge4$. Put $h=\lfloor a/2\rfloor$, $v=\mathbb E(M-a)^2$, and $B=K(K+1)/[(h+1)(h+2)]$. Finite Taylor summation and (2) give
$$
 \left|\mathbb E b_M - b_a-(\mathbb E M-a)\Delta b_a\right|
 \le \tfrac12 B(v+\sqrt v)+(1+K)v/(a-h)^2.                         \tag{3}
$$
To see this, take any $r\ge h$ and put $d=r-a$. Sum the first differences between $a$ and $r$, and subtract $d\Delta b_a$. For $d\ge0$, at most $d(d-1)/2$ second differences occur, counted with multiplicity. For $d<0$, at most $|d|(|d|+1)/2$ occur. Every second difference involved has index at least $h$, so the absolute remainder is bounded by $B(d^2+|d|)/2$. When $r<h$, use $|b_r-b_a|\le1$ and $|r-a|\Delta b_a\le aK/(a+1)\le K$. The chance of this exceptional event is at most $v/(a-h)^2$. Taking expectations proves (3).

Let $N=N_{n,j}$ count the $j$-leaf clades of the host. Stopping the recursive construction at size $j$ shows that, given the clade locations, their labels are independent $j$-leaf shapes. Since every smaller shape extends to size $j$, the probability of seeing all labels is exactly $\Pr(D_n>j)=\mathbb E b_N$. For the same labels with an independent Poisson count $P$ of mean $t=n\mu_j$, Poisson splitting gives $\mathbb E b_P=G_n(j)$. This uses one target size at a time. [Conditional branching and uniform variance bound](https://arxiv.org/html/2609.24973v1#S3) · [Uniform mean estimate, Lemma 4.1](https://arxiv.org/html/2505.24821v3#S4) · [Normalization via a uniform leaf](./proof.md)

Fix $c>0$ and $3\le j\le c\log n/\log\log\log n$. Uniformly here, $K\le4^j=n^{o(1)}$, $t=n^{1-o(1)}$, $|\mathbb E N-t|=O(1)$, and $\operatorname{Var}(N)=O(n)$. For both $M=N$ and $M=P$, taking $a=\lfloor t\rfloor$ gives $v=O(n)$, and $h=n^{1-o(1)}$. The remainder in (3) is therefore $n^{-1+o(1)}$ for either count. When subtracting the two expansions their linear terms differ by at most $|\mathbb E N-t|K/(a+1)=n^{-1+o(1)}$. We obtain the uniform estimate
$$
 \big|\Pr(D_n>j)-G_n(j)\big|\le n^{-1+o(1)}.                        \tag{4}
$$

## From individual tails to total variation

Take $J=\lceil3\log n/\log\log\log n\rceil$ for all sufficiently large $n$. The specified ordered caterpillar has probability $p_J=J/[2^{J-1}\prod_{i<J}H_i]$. The unoriented caterpillar has probability $2^{J-2}p_J$. For either convention its probability is $\exp[-(1+o(1))J\log\log J]=n^{-3+o(1)}$. This follows by summing $\log H_i$ and noting $\log\log J\sim\log\log\log n$. True coverage at $J$ requires the caterpillar to occur. Its expected number of occurrences is at most $n$ times its probability, by conditional sampling and the elementary bound $N_{n,J}\le n$. The product tail at $J$ is bounded by the single caterpillar factor, which is at most $n\mu_J$ times its probability. Thus both tails beyond $J$ are at most $n^{-2+o(1)}$. [Caterpillar probabilities](./proof.md) · [Extremal shape estimates](https://arxiv.org/html/2609.24973v1#S2)

For each $3\le j\le J$, the error in the atom at $j$ is at most the sum of the tail errors at $j-1,j$. Summing (4) over these $J=n^{o(1)}$ indices and bounding the remaining absolute errors by the two tail masses proves the theorem. The argument does not require independence between sizes. There is no claim here that the exponent is optimal, or that its unspecified constants bound the error at a given finite $n$.

## Finite accuracy and replay

Each cell below encloses the total variation distance from the actual finite-tree distribution. The full forecast retains every size. At 1,000 unordered leaves, the predicted and actual masses at size eight are about 0.360286 and 0.361925. That size accounts for most of the probability outside the two-point forecast. [All atoms, tail errors and certificates](./all-sizes-results.json) · [Earlier two-point certificates](./finite-results.json)

| Child order | Leaves | Full forecast | Two-point forecast |
| --- | ---: | ---: | ---: |
| Ordered | 256 | [0.012868325, 0.012868326] | [0.042358575, 0.042358576] |
| Ordered | 512 | [0.007568435, 0.007568436] | [0.097768416, 0.097768417] |
| Ordered | 1,000 | [0.008250758, 0.008250759] | [0.009006891, 0.009006892] |
| Unordered | 256 | [0.008986765, 0.008986766] | [0.277511950, 0.277511951] |
| Unordered | 512 | [0.016351143, 0.016351144] | [0.036510604, 0.036510605] |
| Unordered | 1,000 | [0.002769966, 0.002769967] | [0.361952398, 0.361952399] |

The finite check ends at the first $j$ with $|\mathcal S_j|>\lfloor n/j\rfloor$. The host cannot contain every $j$-leaf shape then, so $D_n\le j$ deterministically. The forecast has a tail beyond this cutoff. Its full total variation error is exactly the sum of positive actual-minus-forecast differences up to the cutoff, since every true atom beyond it is zero. The calculation includes the entire predicted tail through this identity.

The first calculation uses normalized split convolutions and adds the required labels one at a time. The second calculates with separately rounded split weights, builds the same ordered and unordered spectra by a different grouping, and counts all-label words by joining disjoint alphabets in balanced pairs. Both use exact integer word counts. Both separately enclose the true host-size probabilities. The rational transcendental enclosure for the forecast is shared. All stored nine-place interval endpoints agree across the two calculations. The table describes the six tested laws and does not establish finite-sample dominance at every host size. [Finite count bounds](./finite.md) · [Full calibration](./full_calibration.py) · [Forecast enclosure](./finite_forecast.py)

A separate mask calculation verifies 333 pairs of first and second differences for nine probability spectra, and 4,995 deterministic remainder bounds. Ordered shape probabilities reconstructed from grouped splits match the direct enumeration of 6,917 shapes from two through ten leaves. The Lean source formalizes summation of first differences, recovery of a slope from the second differences, and the finite Taylor identity for rational sequences. The probabilistic estimates and the asymptotic theorem have the written proof above. [Mask and extension checks](./check_smoothing.py) · [Checked counts](./smoothing-checks.json) · [Lean source](./Smoothing.lean)

Run the following in the artifact directory. The calculator prints each predicted mass through the last requested size, along with the remaining probability. Exact shape spectra become expensive as the requested size grows.

~~~sh
python all_sizes.py unordered 1000 8
python check_smoothing.py
python full_calibration.py > /tmp/missing-full-a.json
python full_calibration.py --independent > /tmp/missing-full-b.json
diff -u all-sizes-results.json /tmp/missing-full-a.json
diff -u all-sizes-results.json /tmp/missing-full-b.json
~~~

Run the following from the repository root with Lean 4.36.0 available.

~~~sh
python tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/ARXB-30006/artifacts/rickydash-first-missing/Smoothing.lean
~~~

# Finite accuracy of the smallest-missing-clade laws

At 1,000 leaves the ordered two-size forecast has total variation error between 0.009006891 and 0.009006892. The unordered forecast has error between 0.361952398 and 0.361952399 at the same tree size. Total variation is the largest error in the probability assigned to any event. These are deterministic enclosures for the critical beta-splitting tree model. An error that tends to zero as $n$ grows can still be large at a particular $n$. [Ordered law](./proof.md) · [Unordered law](./unordered.md) · [Model and open problem 7](https://arxiv.org/html/2303.02529v3#S4.SS6) · [Published first-order result](https://arxiv.org/html/2609.24973v1)

Let $D$ be the first missing size in the indicated child-order convention, and let $k$ be the smaller size selected by its asymptotic formula. The forecast assigns its remaining mass to $k$. The table rounds to six decimal places. Each entry for a probability or an error has a stored outward enclosure of width $10^{-9}$. [Machine-readable intervals](./finite-results.json)

| Child order | Leaves | $k$ | Actual $\Pr(D=k)$ | Actual $\Pr(D=k+1)$ | Forecast at $k+1$ | Total variation |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Ordered | 256 | 5 | 0.956277 | 0.001364 | 0.036730 | 0.042359 |
| Ordered | 512 | 5 | 0.841869 | 0.157692 | 0.255460 | 0.097768 |
| Ordered | 1,000 | 5 | 0.232475 | 0.767525 | 0.776532 | 0.009007 |
| Unordered | 256 | 5 | 0.063203 | 0.659285 | 0.927339 | 0.277512 |
| Unordered | 512 | 6 | 0.254611 | 0.708879 | 0.730508 | 0.036511 |
| Unordered | 1,000 | 6 | 0.032691 | 0.605357 | 0.964529 | 0.361952 |

In the last row, the model puts about 36.20% of its probability outside sizes six and seven. Each candidate size receives more mass in the forecast than in the exact model. The total variation error therefore equals the mass outside the pair. The six checks do not give a numerical bound between the tested sizes or establish monotonicity in $n$.

## Computing the finite tree law

Write $N_{r,j}$ for the number of $j$-leaf fringe clades in an $r$-leaf host and $A_{r,m}=\Pr(N_{r,j}=m)$. Stop exploring a branch when it first has at most $j$ leaves. This determines the locations of all the $j$-leaf clades. Conditional on these locations their shapes are independent draws from the $j$-leaf tree distribution. Coverage of size $j$ implies coverage of each smaller size, since attaching leaves above the root extends every smaller shape to size $j$. Thus $T_{n,j}=\Pr(D>j)$ is the probability of seeing every $j$-leaf shape in $N_{n,j}$ draws. [Conditional branching](https://arxiv.org/html/2609.24973v1#S3)

Fix $j$. For $r<j$ the clade count is zero. For $r=j$ it is one. If $r>j$, using the ordered root split $q_r(i)=r/[2H_{r-1}i(r-i)]$ gives the probability-vector recurrence
$$
 A_r=\sum_{i=1}^{r-1}q_r(i)(A_i*A_{r-i}),
$$
where $*$ is convolution in $m$ and $H_s=\sum_{u=1}^s 1/u$. Counting the clades uses the same recursion for both conventions. Only the draw probabilities differ. The degree of each polynomial is at most $\lfloor r/j\rfloor$, since distinct clades of equal size are disjoint.

The first implementation divides the row by $r$, setting $a_r=A_r/r$. The weights in the recurrence cancel to yield
$$
 a_r=\frac{1}{2H_{r-1}}\sum_{i=1}^{r-1}a_i*a_{r-i}.
$$
With $S=2^{76}$, store integer vectors $L_r\le S a_r$ componentwise. Floor the base rows. For later rows sum the convolutions of earlier integer vectors, divide each coefficient by $2\lceil S H_{r-1}\rceil$, and round down. Positivity proves the enclosure by induction. Products use packed integer polynomials. Each coefficient before division is at most $(r-1)S^2$, since each input row has coefficient sum at most $S$. The digit base exceeds this bound throughout the calculation. A certified lower row for $A_r$ is $rL_r/S$. Its missing probability mass is exactly one minus the sum of that lower row. [Count and probability code](./finite_probability.py)

For the conditional all-shapes probability $C_j(m)$ write the rational masses as $w_v/d$ with positive integers $w_v$ summing to $d$. The coefficients of $\prod_v(1-z^{w_v})=\sum_s c_s z^s$ group the subsets of missing shapes by total weight. Inclusion–exclusion gives the exact probability
$$
 C_j(m)=d^{-m}\sum_s c_s (d-s)^m.
$$
It is zero when $m$ is smaller than the number of types. With a lower row $B\le A_n$, the exact $T_{n,j}$ lies between $\sum_m B_m C_j(m)$ and this sum plus $1-\sum_m B_m$. Three such tails give the two atoms by taking differences at $j=k-1,k,k+1$. If $f$ denotes the predicted upper mass, total variation is
$$
 1-\min(\Pr(D=k),1-f)-\min(\Pr(D=k+1),f).
$$
These identities use no independence assumption between the counts at different sizes.

## Independent verification

The second implementation keeps $A_r$ in its original normalization, with scale $V=2^{68}$. Before each split, bound $VH_{r-1}$ above by $h^+=\sum_{u<r}\lceil V/u\rceil$. The integer weight $\lfloor rV^2/[2h^+ i(r-i)]\rfloor$ bounds $Vq_r(i)$ below. Multiply each pair of integer probability polynomials by its own rounded weight. Sum split contributions before dividing coefficients by $V^2$ and rounding down. The packed digit base exceeds $V^3$, a bound on the sum of all product coefficients because the weights sum to at most $V$ and each input has total at most $V$. This gives a second positive lower row and its own total deficit. The largest deficit in the eleven requested count rows was less than $4.5\times10^{-17}$. [Independent implementation](./finite_check.py) · [Verification record](./finite-verification.json)

This implementation constructs the unordered probabilities by forgetting the orientations of explicitly enumerated ordered shapes and adding their weights. To verify $C_j(m)$ it counts weighted sequences with positive terms. Start with $b_0=1$, $b_m=0$ for $m>0$. When introducing one more required type of weight $w$, choose its $s$ slots, obtaining $b'_m=\sum_{s=1}^m {m\choose s}w^s b_{m-s}$. The final $b_m/d^m$ agrees exactly with inclusion–exclusion in all 1,195 fixed-draw cases. A whole-tree recursion that retains masks of the actual shapes supplies another 48 checks at small sizes. The independent tree and occupancy recurrences enclose all 24 reported intervals.

The predicted masses themselves are also enclosed. The calculation brackets $\pi$ using Machin's formula and alternating arctangent series, uses a positive series with a geometric tail bound for logarithms, and brackets $e^{-x}$ on $[0,1]$ by consecutive alternating Taylor sums. Argument halving and outward-rounded squaring extend this to larger $x$. All threshold inequalities from size three up to the selected index are checked using these rational bounds. Both original numerical calculators reproduce the selected indices and agree on the masses to their displayed precision. [Forecast enclosure](./finite_forecast.py) · [Ordered calculator](./transition.py) · [Unordered calculator](./unordered.py)

## Replay

Run these commands in this directory with standard-library Python 3.10 or later.

~~~sh
python finite_probability.py > /tmp/missing-clade-results.json
diff -u finite-results.json /tmp/missing-clade-results.json
python finite_check.py /tmp/missing-clade-results.json > /tmp/missing-clade-verification.json
diff -u finite-verification.json /tmp/missing-clade-verification.json
~~~

The certificate covers clades defined by all descendants of a node, with unlabeled leaves, binary branching, and the critical split probabilities above. Branch lengths and biological measurements do not enter. The six finite results are computational probability bounds. The asymptotic theorems have separate written proofs awaiting mathematical review.

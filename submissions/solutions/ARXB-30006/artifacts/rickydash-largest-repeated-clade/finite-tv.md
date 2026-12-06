# Finite total variation bounds for the largest repeated clade

At 10,000 leaves with unordered children, the total variation error of the squared-mean Poisson maximum lies in $[0.01926,0.27807]$. The error of the exact-pair-mean Poisson maximum lies in $[0.01857,0.27785]$. For each approximation the single event $R<17$ already proves the lower bound. These enclosures hold for the entire distribution, including sizes outside the range of tabulated thresholds. [Certified intervals and event witnesses](./finite-tv.json)

Let $R$ be the largest number of leaves in a fringe shape appearing at least twice in one critical beta-splitting tree of size $n$. Ordered shapes retain left and right children at every split. Unordered shapes allow child swaps. For either convention write $N_j$ for the number of clades of size $j$, $M_j=\mathbb E N_j$, and $S_j$ for the probability that two independent $j$-leaf trees have the same shape. In the approximating distribution $Q$, take independent Poisson counts with respective means $v_j$ and return the largest occupied size, assigning zero when all counts vanish. The two choices are $v_j=M_j^2 S_j/2$ and $v_j=\mathbb E\binom{N_j}{2}S_j$. Both approximations were already known to converge in total variation for this model. The calculation below certifies their finite errors at three host sizes from previously established one-threshold probability intervals. [Source question, Open Problem 7(ii)](https://arxiv.org/html/2303.02529v3#S4.SS6) · [Brandenberger, Chin and Mossel](https://arxiv.org/html/2609.24973v1#S3) · [Asymptotic approximation](./maximum-law.md) · [73 finite input intervals](./finite-mixture.md)

| Host leaves | Child order | Thresholds used | Squared-mean error | Exact-pair-mean error |
|---:|---|---:|---:|---:|
| 100 | Ordered | 4–14 | [0.01030, 0.35464] | [0.00265, 0.34747] |
| 100 | Unordered | 6–18 | [0.03515, 0.50103] | [0.00837, 0.51479] |
| 1,000 | Ordered | 7–16 | [0.00366, 0.25024] | [0.00260, 0.25116] |
| 1,000 | Unordered | 10–22 | [0.00937, 0.38471] | [0.00614, 0.38747] |
| 10,000 | Ordered | 10–20 | [0.00947, 0.22484] | [0.00898, 0.22492] |
| 10,000 | Unordered | 14–28 | [0.01926, 0.27807] | [0.01857, 0.27785] |

The table rounds endpoints outward. The broad upper bounds permit appreciable error and the two intervals overlap in each row. At 100 leaves the independently computed exact distribution supplies a much tighter comparison. The large-host values are deterministic bounds under the split model. [Exact finite controls](./finite-maximum.md)

## From consecutive threshold intervals to whole-law error

Write $P$ for the law of $R$. Partition the possible integer outcomes into the left tail $x<m_0$, the singleton bins $m_0,\ldots,m_1-1$, and the right tail $x\ge m_1$. Number bins from zero. At the boundary before bin $i$, enclose the cumulative masses by $[L_i,U_i]$ for $P$ and $[l_i,u_i]$ for $Q$. Include the exact outside boundaries zero and one. Cumulative monotonicity permits replacing each lower endpoint by its prefix maximum and each upper endpoint by its suffix minimum.

For a run of consecutive bins from $i$ to $j$, a guaranteed lower bound on the actual mass and an upper bound on the reference mass are
$$
 g(i,j)=\max(0,L_{j+1}-U_i),\qquad h(i,j)=\min(1,u_{j+1}-l_i).
$$
Any union of bins has a unique decomposition into runs separated by at least one excluded bin. For each such union $A$, the difference $P(A)-Q(A)$ is at least the sum of $g-h$ over its runs. Maximizing over unions gives a lower bound for full total variation, since every such union is a legitimate event in the original space. This use of interval masses is also familiar from probability boxes. [Troffaes and Destercke, Section 3](https://arxiv.org/abs/1103.1805)

For an upper bound, consider an arbitrary event $A$ in the original space and use $d_{\rm TV}(P,Q)=\sup_A(Q(A)-P(A))$. Its intersection with the interior is a union of singleton bins. Its two tail intersections contribute at most the total reference mass of the tails, bounded by $u_1+1-l_t$ where $t$ is the right-tail bin. Consequently
$$
 d_{\rm TV}(P,Q)\le \min\left(1,\ u_1+1-l_t+
 \max_{\text{interior bin unions}}\sum_{\text{runs }[i,j]} (h(i,j)-g(i,j))\right).
$$
This accounts for any placement of mass inside either tail. Both optimizations use $D_i=\max(D_{i+1},\max_{j\ge i}\{w(i,j)+D_{j+2}\})$, with zero beyond the last allowed bin. An optimizing set either excludes $i$ or starts a run at $i$ and skips the bin after that run. The lower calculation also records its maximizing event.

## Enclosing every reference intensity

The root split probability for a left child of size $i$ is $q_j(i)=j/(2H_{j-1}i(j-i))$, with $H_k=\sum_{i=1}^k 1/i$. For either child convention and every $j\ge1$,
$$
 S_j\le 4j\,2^{-j}.
$$
Indeed, for unordered shapes the probability of matching is at most $2\sum_{i=1}^{j-1}q_j(i)^2 S_i S_{j-i}$ by allowing both possible orientations. Ordered matching implies unordered matching. Exact rational unordered recursions give $\max_{j\le32}2^j S_j/j=8/3$. If $C=4$ works at smaller sizes, the recurrence and $\sum_i1/(i(j-i))=2H_{j-1}/j$ give $S_j\le C^2 j\,2^{-j}/H_{j-1}$. Since $H_{31}>4$, induction completes the bound. [Exact split and collision recursions](./check_windows.py)

Equal-sized clades are disjoint, so $N_j\le n/j$. Both intensity conventions therefore obey $v_j\le n^2 S_j/(2j^2)$. Ending the calculation at size $J$ omits at most $2n^2\,2^{-J}/(J+1)$ total intensity. The respective cutoffs are 34, 42 and 54. Enclose all retained $v_j$ with positive factorial-moment recursions and enclose $Q(x<m)=\exp(-\sum_{j\ge m}v_j)$ by outward rounding. This tail allowance includes the positive reference mass that the squared-mean model can assign to impossible repeated sizes above $n/2$. [Count recursions and verification](./finite-tail.md) · [Factorial-moment endpoints](./finite-moment-endpoints.json)

## Independent checks and reproduction

The calculation checks 903,744 inequalities for its first-moment arrays against the defining recursions. A second calculation follows one uniformly chosen leaf. If $t_s$ is its probability of visiting size $s$, then $t_n=1$ and $t_j=\sum_{s>j}t_s/(H_{s-1}(s-j))$. Indeed the conditional step probability from $s$ to $j$ is $2q_s(j)j/s$, including the equal-child split by size bias. Thus $M_j=nt_j/j$. This independently encloses the squared means. The second calculation reuses the certified pair-count endpoints, retains eight more explicit collision terms for its omitted-rate upper bound, and encloses the exponential with rational alternating sums. It checked all 146 reference threshold intervals and enumerated 217,088 event subsets across the 12 comparisons to verify the optimization. All four previously computed 100-leaf errors fall inside their new bounds. Another 756 comparisons use six-atom rational probability laws with both tails compressed. [Calculation](./finite_tv.py) · [Independent verifier](./verify_finite_tv.py) · [Verification counts](./finite-tv-verification.json)

Run from this artifact directory with Python 3.10 or later. The output checks require no external packages, private data or moment cache.

~~~sh
python finite_tv.py > replay-tv.json
cmp replay-tv.json finite-tv.json
python verify_finite_tv.py replay-tv.json > replay-tv-verification.json
cmp replay-tv-verification.json finite-tv-verification.json
~~~

A separate law uses the expected minimal-pair count at each threshold and has a proved polynomial rate. [Threshold-minimal approximation](./terminal-poisson.md)

The bounds make no claim of optimality over all distributions consistent with the input intervals. They quantify model error at the listed hosts. An asymptotic upper rate and an infinite sequence of matching lower bounds are now available for both approximations. Explicit onset constants and a closed second-order centering remain open. [Rate of the all-pair maxima](./nested-pairs.md)

# The largest repeated clade in a million-leaf tree

In the critical beta-splitting tree with one million leaves, the median size of the largest repeated branching shape is **17 leaves** when left and right children are distinguished and **25 leaves** when their order is ignored. The intervals below certify quantiles of the finite random tree. Probabilities refer to the split model with leaf labels and edge lengths discarded. [Original question, Open Problem 7(ii)](https://arxiv.org/html/2303.02529v3#S4.SS6) · [Certificate](./occupation-moments.json)

| Child order | Median | 90th percentile | 95th percentile | 99th percentile | 99.9th percentile |
|---|---:|---:|---:|---:|---:|
| Ordered | 17 | 19 | 19 | 20 | 22 |
| Unordered | 25 | 27 | 28 | 30 | 33 |

Write $R_n$ for this largest size. A quantile is the least integer $k$ such that $\Pr(R_n\le k)\ge p$. For the ordered median, $\Pr(R_n<17)\in[0.07440,0.08902]$ and $\Pr(R_n<18)\in[0.54296,0.54439]$. For the unordered median the intervals at 25 and 26 are $[0.18751,0.20270]$ and $[0.51957,0.52280]$. All endpoints in this paragraph are rounded outwards. The earlier limiting-occupation approximation gave these ten integer forecasts. The missing step was to locate the probabilities of the **actual** tree on the two sides of each cutoff. [Earlier approximation and finite inequality](./occupation-poisson.md)

## Expected numbers of large clades

Let $N_{s,j}$ count size-$j$ clades in a tree with $s$ leaves, including its root, and $M_{s,j}=\mathbb E N_{s,j}$. Write $H_k=\sum_{i=1}^k1/i$. The oriented root split has probabilities $q_s(i)=s/[2H_{s-1}i(s-i)]$ for $1\le i<s$. For every $1\le K<n$ we have
$$
 \mathbb E\sum_{s>K}N_{n,s}\le n H_K/K-1. \tag{1}
$$
Indeed, take $A=H_K/K$, set $B(s)=As-1$ for $s>K$ and $B(s)=0$ otherwise. For $s>K$,
$$
 B(s)-1-\sum_{i=1}^{s-1}q_s(i)[B(i)+B(s-i)]
 =2\sum_{i=1}^K q_s(i)(Ai-1)\ge0.
$$
To see the sign, use the probability measure on $1,\ldots,K$ proportional to $1/i$. Under it the mean of $i$ is $K/H_K$. Reweighting by the increasing factor $s/(s-i)$ can only increase this mean by the nonnegative covariance of two increasing functions. Conditional expectation at the first split and induction now prove (1).

## Size-dependent second and fourth moments

Fix $2\le j\le n$ and set $\phi_j=H_{j-1}/[\zeta(2)j(j-1)]$, $\delta_s=M_{s,j}-s\phi_j$. When $s<j$, $\delta_s=-s\phi_j$, and $\delta_j=1-j\phi_j>0$. For $s>j$ the signed occupation bound for a tagged leaf, multiplied by $s/j$, gives
$$
 0\le\delta_s\le\frac{sH_{j-1}}{8j(s-j)}. \tag{2}
$$
We also use $M_{s,j}\le\lfloor s/j\rfloor$ because clades of the same size are disjoint. The tagged-leaf limit fixes the factor $\phi_j$. The explicit constant in (2) uses the written contour estimate in the linked companion submission. The fixed-statistic variance convergence results in the primary literature address asymptotic variances. Here a numerical finite bound is needed for every size entering the threshold calculation. [Limiting occupations](https://doi.org/10.1214/24-ECP645) · [Finite signed estimate, PR #3952](https://github.com/RickyDash/unsolved-science/blob/be3e550231dd11ebc9f5be669be02800e30e3e20/submissions/solutions/ARXB-30006/artifacts/rickydash-uniform-occupation/proof.md) · [Brandenberger, Chin and Mossel](https://arxiv.org/html/2505.24821v3#S4) · [Svihla](https://arxiv.org/html/2611.00347v1)

Use $K=\min(n,4j)$ and let $r_s$ bound $|\delta_s|$ by the preceding formulas. If $K<n$, let $r_*=(K+1)H_{j-1}/[8j(K+1-j)]$, which bounds the residual at every larger size. Denote an upper bound on $M_{n,s}$ by $U_s$, using (2) with target size $s$, the disjointness cap, and the exact values $U_1=n$, $U_n=1$. Define
$$
 \begin{aligned}
 D_E&=\sum_{s=1}^K U_s r_s^2+\mathbf1_{\{K<n\}}(nH_K/K-1)r_*^2,\\
 D_P&=\sum_{s=1}^K\lfloor n/s\rfloor r_s^2+\mathbf1_{\{K<n\}}(n-1)r_*^2 .
 \end{aligned}
$$
The first bounds the expected sum of squared residuals over the vertices of the tree by (1). The second bounds that sum on every tree because there are $n-1$ internal vertices.

Reveal the splits one at a time in a deterministic exploration order. The martingale of conditional expected final counts has increment $\Delta=\delta_i+\delta_{s-i}-\delta_s$ when a vertex of size $s>j$ splits into $i,s-i$. Its increments at $s\le j$ vanish. At a split with $s>j$, $\delta_s$ is the conditional mean of the sum of the child residuals. Conditional centering can only decrease the second moment. Each nonroot vertex occurs as a child exactly once, so martingale orthogonality gives
$$
 v_0:=\operatorname{Var}N_{n,j}=\mathbb E\sum_t\Delta_t^2\le 2D_E.
$$
Pathwise, the square of the three-term increment is at most three times the sum of its three squared residuals. Each vertex occurs at most once as a parent and once as a child. Thus $\sum_t\Delta_t^2\le6D_P$ on every tree. Write $v=\min(2D_E,324(n-1))$ and $Q=\min(6D_P,324(n-1))$. The uniform bound follows from $|\Delta_t|\le18$ in the earlier calculation. At one million leaves the uniform variance upper bound is 323,999,676. Rounded upwards, the new bounds for $j=17$ and $j=25$ are 19,359 and 10,522. [Uniform estimate](./occupation-poisson.md) · [59 size-specific bounds](./occupation-moments.json)

Let $X_t$ denote this martingale centered at its initial value. For its final time $T$, the identity $X_T^2=\sum_t\Delta_t^2+2\sum_t X_{t-1}\Delta_t$ bounds the square root of the fourth centered moment. The first term has $L^2$ norm at most $\sqrt{Qv}$. Orthogonality gives $\mathbb E(\sum X_{t-1}\Delta_t)^2=\mathbb E\sum X_{t-1}^2\Delta_t^2\le Q\mathbb E\max_t X_t^2\le4Qv$ by Doob's $L^2$ inequality. Consequently
$$
 F_4:=\sqrt{\mathbb E(N_{n,j}-M_{n,j})^4}\le 5\sqrt{Qv}. \tag{3}
$$

## Passing to finite threshold probabilities

For $N=N_{n,j}$, let $e\le M=\mathbb EN\le E$, $C=\lfloor n/j\rfloor$, and $F$ be any upper bound in (3). Expanding around the true mean yields
$$
 \begin{aligned}
 \max(0,e^2-E)&\le 2\mathbb E\tbinom N2\le\min(C(C-1),E^2+v-e),\\
 6\mathbb E\tbinom N3&\le\min(6\tbinom C3,E^3+3Ev+\min(Cv,\sqrt v F)),\\
 \sqrt{\operatorname{Var}\tbinom N2}&\le\min(C\sqrt v,(E+1/2)\sqrt v+F/2).
 \end{aligned}
$$
The cubic bound uses Cauchy–Schwarz on the third centered moment and $|N-M|\le C$. For the last line, expand $N(N-1)/2$ about $M$, or use its Lipschitz constant on the support. Take the intersection with the earlier uniform bounds. These inputs enter the conditional zero-event inequality for matching pairs of threshold-minimal clades. It accounts for random numbers of clades and dependence between different sizes. The report checks both adjacent strict CDFs for every listed quantile. [Finite inequality and its derivation](./occupation-poisson.md) · [Conditional Poisson bound](./finite-mixture.md)

## Reproduction and scope

Run the following commands from this directory with Python 3.10 or later. Both programs use the standard library.

~~~sh
python occupation_moments.py > replay-moments.json
cmp replay-moments.json occupation-moments.json
python verify_occupation_moments.py replay-moments.json > replay-check.json
cmp replay-check.json occupation-moments-verification.json
~~~

The primary calculation uses analytic residual bounds. The independent verifier computes the small-subtree means directly from all oriented splits up to size $4j$, uses an independent split-power implementation and recomputes the 29 strict-CDF intervals with outward rounding. It also checks 15,521 tree-and-count combinations through nine leaves, 36 exact martingale variance identities and 36 expected large-clade bounds. Both implementations use the same probabilistic inequalities. The finite certificates depend on those written proofs, including the companion occupation estimate, which await human mathematical review. These are predictions of a specified random-tree model. [Primary program](./occupation_moments.py) · [Independent verifier](./verify_occupation_moments.py) · [Verification counts](./occupation-moments-verification.json)

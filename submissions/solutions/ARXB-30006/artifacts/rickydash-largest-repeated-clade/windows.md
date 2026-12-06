# The largest repeated clade at a specified threshold

In a single discrete critical beta-splitting tree on $n$ leaves, write $Y_j$ for the number of unordered pairs of distinct size-$j$ clades with identical shapes. Either keep the child order everywhere or forget it everywhere. Leaf labels and edge lengths are discarded. Let $R_n$ be the largest size with a repeat. Put $N_j=$ number of size-$j$ clades, $M_j=\mathbb E N_j$, $p_j(t)=\mathbb P(T_j=t)$, $S_j=\sum_t p_j(t)^2$, $\rho=\lim S_j^{1/j}<1$, and $L=\log(1/\rho)$. All logarithms are natural. Define the deterministic intensities

$$\lambda_j=\tfrac12 M_j^2 S_j,\qquad \Lambda_B=\sum_{j\in B}\lambda_j.$$

The intensities use the squared mean count. Their difference from an exact finite-tree pair expectation matters at small sizes. The statements below concern the specified asymptotic regimes.

**Neighboring sizes.** Take $I=[m,b]\cap\mathbb Z$, $b=m+d$, with $m\to\infty$, $b=n^{o(1)}$ and $\log(d+1)=o(\log m)$. If $\Lambda_I=O(1)$, the total variation distance between $(Y_j)_{j\in I}$ and the product of independent Poisson laws with means $(\lambda_j)_{j\in I}$ tends to zero. This allows a growing set of sizes and arbitrary variation among their intensities.

**Maximum.** Suppose $m\to\infty$, $|m-2\log n/L|=O((\log m)^A)$ for some fixed $A\ge1$, and $\Lambda_{[m,n]}=O(1)$. Then the total number of equal pairs at sizes at least $m$ has total variation distance $o(1)$ from $\operatorname{Pois}(\Lambda_{[m,n]})$. In particular

$$\mathbb P(R_n<m)=\exp(-\Lambda_{[m,n]})+o(1).$$

Every fixed positive limiting value of $\Lambda_{[m,n]}$ occurs along a sequence satisfying these conditions with $A=1$. The no-repeat probability therefore attains every limit strictly between zero and one. The intensity is computable from finite split recursions. An explicit centering and periodic profile for arbitrary $n$ require more information about the individual $S_j$.

The earlier result in this PR determines the leading size and a Poisson law at a single specified size. A collision at a larger clade can force one at a descendant, so multiplying the one-size probabilities would leave a dependence gap. The stopping argument below treats those descendants explicitly. [Earlier version of this PR](https://github.com/Okidoki9903/unsolved-science/pull/3951) · [Aldous and Janson, Open Problem 7](https://arxiv.org/html/2303.02529v3#S4.SS6) · [Brandenberger, Chin and Mossel, Lemma 3.1](https://arxiv.org/html/2609.24973v1#S3)

## Counting the clades removed by a single cut

The subsequent all-size collision estimate removes the threshold restrictions for the maximum. The neighboring-size theorem below remains the input for coupling its upper counts. [Full distribution in total variation](./maximum-law.md)

The recursive tree splits a size-$l$ vertex into ordered sides of sizes $i,l-i$ with probability $q(l,i)=l/[2H_{l-1}i(l-i)]$, where $H_r=\sum_{i=1}^r 1/i$ and $H_0=0$. Children evolve independently. Expose splits only at nodes larger than $b$. Retain the stopped nodes of sizes in $I$, writing $K_j$ for their counts. Given the exposed tree, the retained interiors are independent draws from their respective size laws, including across sizes. Write $O_j=N_j-K_j$. Every omitted size-$j$ node has a direct parent of size $j<l\le b$. The expected number of size-$j$ children of a size-$l$ parent is $2q(l,j)$, also when both children have size $j$. Exposing up to size $l$ before sampling these splits gives the exact identity

$$\mathbb E O_j=\sum_{l=j+1}^b M_l\,2q(l,j).\tag{1}$$

Here and below $b<n$ eventually. Lemma 3.1 of Brandenberger, Chin and Mossel and its proof give $M_j=\Theta(n\log j/j^2)$ and $\operatorname{Var}(N_j)\le Cn$ for $2\le j=n^{o(1)}$. The bounds apply uniformly in this window, since any sequence of violating indices would itself be $n^{o(1)}$. We have $b/m\to1$ and $\sup_{j,l\in I}M_l/M_j=O(1)$. Thus (1) gives, with an absolute constant $C'$,

$$\sup_{j\in I}\frac{\mathbb E O_j}{M_j}\le C'\frac{H_d}{H_{m-1}}=o(1).\tag{2}$$

Indeed $2q(l,j)=(l/j)/[H_{l-1}(l-j)]$. Also $\min_{j\in I} M_j\to\infty$. A union bound and Chebyshev's inequality show that $G=\{\max_{j\in I}|N_j/M_j-1|\le n^{-1/8}\}$ has probability tending to one. Its complement has probability $O((d+1)b^4/n^{3/4})$.

Let $W_j$ count the equal pairs among retained size-$j$ nodes. For each $j$ separately, exposing splits above size $j$ determines both $N_j$ and which size-$j$ nodes were omitted, from their parent sizes. Their shapes are still independent. The expected number of affected pairs conditional on this exposure is exactly $[\binom{N_j}{2}-\binom{K_j}{2}]S_j\le N_j O_j S_j$. Bound the probability of an affected pair at this size on $\{N_j\le2M_j\}$, an event measurable in this exposure. Sum the resulting bounds and add $\mathbb P(G^c)$. This yields

$$\mathbb P(\exists j\in I:\ Y_j\ne W_j)\le \mathbb P(G^c)+2\sum_{j\in I} S_j M_j\,\mathbb E O_j=o(1).\tag{3}$$

Using separate size-$j$ exposures in (3) avoids conditioning the shapes on counts at lower sizes.

## Independent rare pairs at the cut

For $k$ independent samples from $p_j$, indicators of equal pairs with disjoint sample indices are independent, jointly outside each pair's neighborhood. A pair has at most $2k$ overlapping neighbors including itself. A distinct overlapping pair of indicators has joint probability $\sum_t p_j(t)^3\le p_j^* S_j$, where $p_j^*=\max_t p_j(t)$. The dependency-graph bound of Arratia, Goldstein and Gordon gives total variation error at most $C k^3 S_j(S_j+p_j^*)$ in approximation by a Poisson variable of mean $\binom{k}{2}S_j$. For $k=0,1$ the error is zero. [Arratia, Goldstein and Gordon, Theorem 1](https://doi.org/10.1214/aop/1176991491)

The finite certificate and extremal-shape estimates in the single-size proof imply $p_j^*/\sqrt{S_j}\to0$ exponentially for both shape conventions. Also $S_j\to0$. Since $M_j\sqrt{S_j}\le\sqrt{2\Lambda_I}$, both $\max_{j\in I} M_jS_j$ and $\max_{j\in I}M_jp_j^*$ tend to zero. On the cut-measurable event $K_j\le2M_j$ for every $j$, the sum of the conditional errors is bounded by
$C'\Lambda_I\max_{j\in I}M_j(S_j+p_j^*)=o(1)$. Its complement has probability at most $\mathbb P(G^c)$. Conditional independence at the cut and the product coupling bound therefore approximate the vector $W$ by a mixture of Poisson products with random means $\binom{K_j}{2}S_j$. [Single-size maximal-atom gap and certificate](./poisson.md)

On $G$, $|K_j-M_j|\le n^{-1/8}M_j+O_j$ and $K_j+M_j\le3M_j$. Consequently
$$\sum_{j\in I}\left|\tbinom{K_j}{2} S_j-\lambda_j\right|
\le C\left[(n^{-1/8}+1/\min_{j\in I}M_j)\Lambda_I+
\sum_{j\in I}\lambda_j O_j/M_j\right].$$
The last sum has expectation $o(1)$ by (2). The sum of the intensity differences tends to zero in probability. Two Poisson products can be coupled with discrepancy probability at most one or the sum of the absolute differences in their means, whichever is smaller, by adding independent Poisson increments. Taking expectations proves that the mixture can be replaced by the deterministic product. Equation (3) completes the joint result.

## Passing to the maximum

The critical-radius doubling bound from the averaged collision proof gives $S_j\le C j^2 H_j^2\rho^j$ for every $j$. Specifically, section 2 bounds all normalized partial sums by $K H_j^2$, and a single positive summand is bounded by the sum. Equal-size clades are disjoint, so $N_j\le n/j$. Exposing above $j$ gives $\mathbb E Y_j=\mathbb E\binom{N_j}{2}S_j$. Therefore both $\sum_{j>b}\mathbb E Y_j$ and $\sum_{j>b}\lambda_j$ are at most
$$C n^2\sum_{j>b}H_j^2\rho^j\le C_\rho n^2 H_{b+1}^2\rho^b.$$
For the last bound use $H_{b+1+r}\le (r+1)H_{b+1}$ and sum a geometric series weighted by $(r+1)^2$. Take $d=\lceil(\log m)^{A+2}\rceil$. The tail tends to zero, since $2\log n-Lm=O((\log m)^A)$ and $Ld$ dominates this error. The interval meets the joint theorem's width condition. Adding independent Poisson counts adds their means. Markov's inequality removes the upper tail counts with probability $1-o(1)$. The event that the total is zero is exactly $R_n<m$. [Critical-radius bound and averaged equivalent, sections 2–3](https://github.com/RickyDash/unsolved-science/blob/6afa2ff6d30c5aa8e112c61033d98c3b381a2219/submissions/solutions/ARXB-30006/artifacts/rickydash-averaged-collision-prefactor/proof.md)

To realize prescribed intensity $a>0$, the averaged equivalent in that source first gives infinitely many $m$ with $S_m\ge c m\log m\,\rho^m$, for some $c>0$. Otherwise a weighted average with strictly positive limiting value would eventually be bounded by less than half that value. Use these $m$. Extend $M_{n,j}=0$ for $j>n$. For all $n$ the same geometric bound gives $\Lambda_{[m,n]}\le C_\rho n^2 H_m^2\rho^m$. For $n=\lceil\rho^{-m/2}m^2\rceil$, the primary estimate $M_{n,m}\ge c' n\log m/m^2$ gives $\lambda_m\ge c''m(\log m)^3$. Choose the *first* $n$ at which $\Lambda_{[m,n]}\ge a$. These lower and upper bounds on $n$ place $2\log n/L=m+O(\log m)$.

Under deletion of a uniform leaf the count of any one size $j\ge2$ changes by at most one, as shown in the single-size proof. Thus $|M_{n,j}-M_{n-1,j}|\le1$, including the extension by zeros. Set $B_m=\sum_{j\ge m}S_j\to0$. By Cauchy–Schwarz the increase in intensity at the first crossing is at most $\sqrt{2aB_m}+B_m/2$, applying the bound at $n-1$. No monotonicity in $n$ is needed. This proves the realization assertion. [Sampling consistency, Theorem 21](https://arxiv.org/html/2303.02529v3#S5.SS1)

## Finite checks and use

Run `python check_windows.py` in this directory and compare its standard output with `window-checks.json`. Enumeration through ten leaves covers 92 bands and shape conventions, 192 sizewise checks of (1) and of the exact expected affected-pair count, and 7,084 conditional joint shape profiles. A separate 18-leaf cut has two four-leaf clades and two five-leaf clades. All 4,900 ordered completions give the expected product law for both nonconstant match indicators, in each orientation convention. These finite checks test the identities used in the written asymptotic proof. Lean coverage in this PR is confined to the finite inequalities described in the single-size proof.

For a small finite instance, run `python check_windows.py --intensity 16 5` to evaluate both deterministic intensities $\Lambda_{[5,16]}$ exactly from split recursions. The maximum theorem gives asymptotic error under its stated conditions. The exact rational calculation is intended for modest input sizes.

# A joint Gaussian approximation at arbitrary subcritical levels

In the same critical beta-splitting cladogram, let $W_n(h)$ count edges crossing level $h$ of its drawing, $w_h$ be the limiting mean per leaf, and $\sigma_h$ the actual finite standard deviation. Let $\alpha=1/\sqrt{C_{\rm ht}}$, with $C_{\rm ht}$ the constant in the leading maximum height $C_{\rm ht}\log^2 n$. The separated-level theorem identifies independent fluctuations at distinct positive fractions of that height. This extension gives an approximation for adjacent, coinciding and fixed levels as well. [Source drawing](https://arxiv.org/html/2303.02529v3#S6.SS1) · [Separated-level proof and exact mixed-moment recursion](./joint-levels.md)

**Theorem.** Fix $d\ge1$ and $0<Q<1$. For any integers $1\le h_i\le Q^2 C_{\rm ht}\log^2 n$, write

$$
Z_i=\frac{W_n(h_i)-nw_{h_i}}{\sigma_{h_i}},\qquad
R_{ij}=\operatorname{Corr}(W_n(h_i),W_n(h_j)).
$$

For large $n$ these variances are positive. Let $G_R$ be a centered Gaussian vector with covariance $R$. There are constants $c,C>0$ depending only on $d,Q$ such that

$$
\sup_{h_1,\ldots,h_d}\ \sup_{x\in\mathbb R^d}
\left|\mathbb P(Z_i\le x_i,\ 1\le i\le d)-
\mathbb P((G_R)_i\le x_i,\ 1\le i\le d)\right|\le Cn^{-c}.
$$

The covariance in this formula can be computed for the actual tree size by the exact mixed-moment recursion. It may be singular, for example if two heights agree. Along every sequence for which $R$ converges, the vector converges to the centered normal with that limiting covariance. At near-coincident rising heights this identifies the joint Gaussian approximation without requiring or establishing a closed formula for the limiting correlation. The result includes a polynomial **one-dimensional** approximation down to level one. Level zero is deterministic.

## 1. A uniform choice of size ranges

Order the coordinates by $q_i=\alpha\sqrt{h_i}/\log n\in[0,Q]$. We use a small fixed $\epsilon>0$, chosen for a neighborhood of a given tuple in §3. Let $l_i$ be the largest power of two at most $\max(1,n^{q_i-\epsilon})$, and $m_i$ the smallest power of two at least $n^{q_i+\epsilon}$. Take $\epsilon<1-Q$. Let $F_i$ count clades with sizes in $(l_i,m_i]$ and height above $h_i$, and put $U_i=(F_i-\mathbb E F_i)/\sigma_{h_i}$. Uniformly for $q_i\in[0,Q]$ and $h_i\ge1$,

$$
\sigma_{h_i}^2=n^{1-q_i+o(1)},\qquad \|Z_i-U_i\|_2=O(n^{-a})
                                                                     \tag{1}
$$

for some $a=a(Q,\epsilon)>0$. For the variance exponent, a sequence of bounded heights has a constant subsequence and positive limiting variance per leaf there. For every sequence with heights tending to infinity, the two-sided moving-level variance theorem gives $\log(\sigma_h^2/n)=-\alpha\sqrt h+o(\sqrt h)$. Since $\sqrt h=O(\log n)$, the subsequence criterion gives the uniform $o(1)$ in (1). For the upper omitted clades, the sum of the dyadic standard deviations is at most $C\sqrt n(1+\log m_i)^2/\sqrt{m_i}$, plus one for the root indicator. If $q_i\le\epsilon$ there are no internal clades below the lower cutoff. If $q_i\ge\epsilon$, apply the one-level bound for the **sum** of the omitted low dyadic standard deviations on $[\epsilon,Q]$. Take its relative parameter $\delta$ so small that $(\delta/\alpha)q_i<\epsilon/2$ throughout. Our omitted lower bands are a subset of its lower bands. This gives a polynomial relative error with a uniform exponent. The deterministic mean shift is $O((1+\log n)/\sigma_{h_i})$. [Variance and mean estimates](./moving-width.md) · [Dyadic localization, §1](./moving-clt.md)

## 2. Nearby levels inside one common cut

For a group $J$ of coordinates let $u=\min_{i\in J}q_i$, $v=\max_{i\in J}q_i$, $s=v-u$, $m=\max_{i\in J}m_i$, and $l=\min_{i\in J}l_i$. Cut the tree into its first blocks of size at most $m$ and denote the skeleton with its boundary sizes by $\mathcal B$. Each $F_i$ in the group is a sum of counts in these same independent boundary blocks. Write $\mu=\mathbb E(U_J\mid\mathcal B)$ and $V=\operatorname{Cov}(U_J\mid\mathcal B)$.

The skeleton mean bound gives $\mathbb E\mu_i^2=O(n^{-\epsilon+o(1)})$. The means of the tall-clade tolls are bounded by one for every size, so the split-variance proof applies above the common cutoff $m$, giving an unnormalized bound $Cn(1+\log m)^3/m$. This holds even if a coordinate's own $m_i$ is strictly smaller. [Boundary-sum and skeleton-mean bounds, equations (2)–(3)](./moving-clt.md)

For a block of $j\le m$ leaves, a local count is at most $(j/l)D_j$ and vanishes at $j\le l$. With $L=1+\log(n+1)$ the height bounds give $\mathbb E D_j^4\le C L^8$. Each unnormalized block covariance is consequently a deterministic size weight of absolute value at most $C(m/l)^2 L^4$ and the weight at size one is zero. The boundary-weight variance bound $Cn\|g\|_\infty^2 L^3/m$ holds also for signed weights. For all $i,k\in J$,

$$
\operatorname{Var}V_{ik}\le
\frac{Cn(m/l)^4L^{11}}{m\,\sigma_{h_i}^2\sigma_{h_k}^2}
\le n^{-1+v+4s+7\epsilon+o(1)}.                                    \tag{2}
$$

For conditionally centered normalized block vectors $X_B$, at most $n/l$ blocks can contribute. The same counting bound and the fourth height moment give, uniformly over the skeleton,

$$
\sum_B\mathbb E(\|X_B\|_2^4\mid\mathcal B)
\le C_d\frac{n}{l}(m/l)^4L^8\max_{i\in J}\sigma_{h_i}^{-4}
\le n^{-1+v+5s+9\epsilon+o(1)}.                                    \tag{3}
$$

Here $m\asymp n^{v+\epsilon}$ and $l\ge n^{u-\epsilon}/2$, including at $u=0$. If $5s+9\epsilon<(1-Q)/2$, (2)–(3) are polynomially small. Total covariance, (1) and the bound on $\mu$ imply $\mathbb EV_{ik}=R_{ik}+O(n^{-a_1})$. With (2) this also gives $\mathbb E|V_{ik}-R_{ik}|=O(n^{-a_1})$ after reducing $a_1>0$.

For a bounded smooth test $f$ on the group, let $\|D^k f\|_\infty$ bound all order-$k$ partial derivatives. Conditional Taylor replacement of the independent $X_B$ by centered normal vectors of the same block covariances cancels all first- and second-order terms. The sum of third absolute moments is bounded by the square root of the product of $\operatorname{tr}V$ and the fourth-moment sum in (3). The Gaussian replacements obey the same bound up to a constant, since their fourth norm moment with covariance $A$ is $(\operatorname{tr} A)^2+2\operatorname{tr}(A^2)$. The expected trace is bounded by (1). Taking expectations of the absolute conditional errors therefore gives a polynomial error times $\|D^3 f\|_\infty$.

For any positive semidefinite $A,B$, centered Gaussians with these covariance matrices satisfy

$$
|\mathbb E f(G_A)-\mathbb E f(G_B)|
\le \tfrac12\|D^2 f\|_\infty \sum_{i,k}|A_{ik}-B_{ik}|.
$$

Indeed, interpolate by $\sqrt t\,G_A+\sqrt{1-t}\,G_B$ with independent Gaussians. Differentiate the expectation and integrate by parts in standard Gaussian coordinates to get $\frac12\sum_{i,k}(A_{ik}-B_{ik})\mathbb E[\partial_{ik} f]$. This works for singular matrices by representing each Gaussian as a linear image of a standard one and taking endpoint limits. Applying the inequality conditionally, then removing $\mu$ by the first derivative bound, proves

$$
\mathbb E\left|\mathbb E(f(U_J)\mid\mathcal B)-\mathbb E f(G_{R_{JJ}})\right|
\le C n^{-a_2}\sum_{k=1}^3\|D^k f\|_\infty .                       \tag{4}
$$

All constants here are uniform for the stated bound on the group span, with a strict margin. The comparison uses no inverse covariance or lower bound on an eigenvalue. [Gaussian differentiation with respect to covariance](https://doi.org/10.1007/s10959-020-01017-w)

## 3. Joining the groups and obtaining uniform constants

Fix a point of the compact ordered simplex $0\le q_1\le\cdots\le q_d\le Q$. At this point put coordinates of equal value in the same group. If there is more than one group, write $\Delta>0$ for the smallest gap between their distinct values. Choose a neighborhood so small that all group spans $s$ are small relative to $1-Q$, adjacent groups keep a positive gap $g\ge\Delta/2$, and each span is less than $g/4$. Choose $\epsilon>0$ with $5s+9\epsilon<(1-Q)/2$ uniformly in that neighborhood and $3\epsilon<g/8$ when a gap is present. For a single group, only the span condition is needed.

Consider a lower group with upper exponent $v$, and any higher coordinate $j$. Its clades have $l_j>m$ for sufficiently large $n$. In each lower block cap the count for coordinate $i$ at $K_i=C_R(m/l_i)L^2$. As in the separated-level proof, the $L^2$ error after division by $\sigma_{h_i}$ is polynomially small by the height tail, and can be made arbitrarily small in polynomial order by increasing $C_R$. For a smooth function of the lower vector its one-block oscillation after capping is at most $\|Df\|_\infty\sum_{i\in J} K_i/\sigma_{h_i}$. For each higher coordinate use the previously proved influence sum, bounded in expectation by $C nL^2/l_j$. The conditional covariance inequality now gives terms controlled by

$$
\frac{K_i nL^2}{l_j\sigma_{h_i}\sigma_{h_j}}
\le n^{\,v-(q_i+q_j)/2+3\epsilon+o(1)}
\le n^{(s-g)/2+3\epsilon+o(1)}.                                    \tag{5}
$$

This is polynomially small throughout the neighborhood. In particular each true correlation across groups is polynomially small: use the linear lower and upper coordinates, remove the cap in $L^2$, and apply the bound on the lower conditional mean together with (1). For a product of bounded smooth tests of the groups, telescope the upper product in each coordinate before applying the same influence inequality. Its contribution is bounded by (5) times constants depending on $d$ and the product of the two first derivative bounds. [Single-block influence, cap and conditional covariance proof](./joint-levels.md)

Apply (4) and (5) successively to the lowest remaining group to compare the joint smooth rectangle test with the normal vector whose covariance keeps the true within-group blocks and sets its cross-group entries to zero. The Gaussian interpolation inequality then restores the true cross-group covariance for a polynomial cost times the second derivative bound. Replace $U$ by $Z$ using (1). Smooth the rectangle on distance $t$ in each coordinate. All first to third partial derivatives of the product cutoff are bounded by $C_d t^{-k}$ at order $k$. The transition has Gaussian probability at most $C_dt$ because each coordinate has variance one, including in singular joint laws. As in the separated-level proof, choosing a small negative power of $n$ for $t$ yields a polynomial rectangle error uniform on this neighborhood. A finite subcover of the compact ordered simplex gives the constants for all choices of heights. The finitely many coordinate permutations preserve the assertion.

## 4. Joint fluctuations with the total drawn length

The theorem and (5) also identify the joint limit of two normalizations of one tree. Take the entire profile $((W_n(h)-nw_h)/\sqrt n)_{h\ge0}$ in $\ell^1$, together with any fixed number of individually standardized widths at distinct positive fixed fractions below the leading height. Their joint limit consists of the earlier entire Gaussian profile and **independent standard normals independent of that profile**. In particular, the $\sqrt n$-scale fluctuation of the total drawn length is independent in the limit of a fluctuation at any such rising level.

For any fixed finite set of positive integer heights their $q$'s tend to zero. The covariances of their own standardized fluctuations converge by the fixed-profile theorem. They are separated from the distinct positive limiting $q$'s, so (5) makes all cross-group covariances vanish. Apply the joint approximation, then restore the fixed-coordinate $\sqrt n$ normalization using the positive limits $\sigma_h/\sqrt n$. The fixed profile is tight in $\ell^1$ and the finite vector is tight by the joint normal theorem. In any product subsequential limit, the finite fixed-coordinate distributions determine the entire $\ell^1$ component and its independence. Summation is continuous on $\ell^1$, giving the length assertion. [Full-profile tightness and length law](./fluctuations.md)

## Exact checks and limitations

The program enumerates finite ordered trees, conditions on a common upper skeleton and compares the conditional vector means, the full covariance matrices and the fourth moments of the Euclidean norm with independent boundary-block calculations. It checks the variance of each conditional covariance entry using a separate recursion on split sizes and checks total covariance entry by entry. Of 208 skeleton and parameter combinations, 193 have nonzero singular conditional covariance, three have full rank, and twelve have zero conditional covariance. The cases include repeated coordinates. For independent centered block vectors with covariances $A_b$, the fourth norm moment of their sum equals the sum of their fourth norm moments plus $\sum_{b<c}(2\operatorname{tr}A_b\,\operatorname{tr}A_c+4\operatorname{tr}(A_b A_c))$. This identity supplies the independent finite fourth-moment check. [Exact output](./joint-block-checks.json) · [Runnable code](./check_joint_blocks.py)

~~~sh
python check_joint_blocks.py | cmp - joint-block-checks.json
~~~

The localization, probability estimates and limiting theorems have written proofs. The code checks the stated finite identities. The shared Lean file formalizes the structural witness and tree-counting lemmas. The asymptotic correlation of adjacent rising levels, the behavior of finer contrasts with nearly cancelling coordinates, the extreme-value distribution and the critical window are open here.

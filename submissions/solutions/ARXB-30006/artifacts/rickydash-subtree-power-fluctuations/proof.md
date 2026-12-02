# Joint fluctuations of subtree power sums in the critical beta-splitting tree

Let $S_n(p)=\sum_C |C|^p$, summed over all internal clades of the discrete critical beta-splitting tree on $n$ leaves, including the root. The children of a size-$k$ clade have ordered sizes $i,k-i$ with probability $k/(2H_{k-1}i(k-i))$. Write $H_j=\sum_{i=1}^j1/i$, and use natural logarithms. The statistic depends only on unordered clades. It is the one in Open Problem 16 of Aldous and Janson. [Survey, §6.2](https://arxiv.org/html/2303.02529v3#S6.SS2)

## Result and overlap with prior work

On the standard exchangeable fragmentation coupling, simultaneously for each fixed finite collection of real exponents $p>1$,

$$\frac{S_n(p)}{n^p\log n}\ \longrightarrow\ I_p=\int_0^\infty\sum_j X_j(t)^p\,dt\qquad\text{in }L^2.$$

Here $X_j(t)$ are the clade frequencies in a **single common** continuous-time critical fragmentation. For $p,q>1$ put $h_p=\psi(p)-\psi(1)$ and let $B$ be the beta function. Then

$$\mathbb E I_p=1/h_p,\qquad
\operatorname{Cov}(I_p,I_q)=\frac{h_p+h_q-h_{p+q}+B(p,q)}{h_p h_q h_{p+q}}.$$

Every diagonal term is strictly positive. For example, the covariance matrix of $(I_2,I_3)$ has entries $2/11,4/25,20/137$ on the upper triangle and determinant $888/941875>0$. Thus cubic and quadratic clade sums have correlated, distinct fluctuations. Joint $L^2$ convergence gives the corresponding leading finite-tree covariances on the $n^{p+q}\log^2 n$ scale.

Song's Theorem A already gives the leading means for these power tolls. His Theorem 10.4 gives the critical cophenetic marginal law by its moments, including its variance constant $1/22$. Section 12(1) asks for an identification on the continuum fragmentation. The result here supplies that identification as $I_2/2$, the joint coupling for all real $p>1$, and the mixed covariance. Aldous and Janson supply the fragmentation construction and the two-tag separation identity. Bertoin had already characterized areas of self-similar fragmentations in continuous time. Changing the clock locally by $x^{p-1}$ on a block of mass $x$ turns the corresponding self-similar area into the integral $I_p$. The new link proved below concerns discrete clade sums with their logarithmic normalization and different powers on the same fragmentation. [Song, Theorems A and 10.4 and §12](https://doi.org/10.5281/zenodo.23201157) · [Aldous and Janson III, §4](https://arxiv.org/abs/2412.09655) · [Bertoin's area theorem](https://arxiv.org/abs/1101.3965) · [Previous occupation calculation](https://github.com/RickyDash/unsolved-science/tree/research/arxb-30006-weighted-reward-asymptotics)

The boundary calculation identifies the joint limit of the centered Sackin and Colless indices and the total cophenetic index. Its limiting covariance between each centered index and the cophenetic index is $1/\pi^2$. [Boundary proof](entropy.md)

## From the discrete clades to an integral

Use the exchangeable partition process of Aldous and Janson III. Its restriction to $n$ labels is the continuous-time critical tree. Each size-$k$ block, $k\ge2$, splits at rate $H_{k-1}$ with the discrete split law above. Ignoring the times yields the discrete tree. In the infinite fragmentation the symmetric binary dislocation intensity is $\nu(du)=du/(2u(1-u))$ on $(0,1)$, with zero erosion. This is equivalent, on symmetric functions, to the authors' measure on $(1/2,1)$. Two specified tags separate at rate $H_1=1$. [Primary construction and equations (4.6), (4.12), (4.13)](https://arxiv.org/abs/2412.09655)

At time $t$, let $k$ range over block sizes of the $n$ labels, counting one size for every block. Set

$$A_{n,p}(t)=\sum_{k\ge2}(k/n)^p,\qquad G_{n,p}(t)=\sum_{k\ge2}(k/n)^p H_{k-1}/\log n.$$

The sum of $(k/n)^p/\log n$ over actual splitting events is exactly $S_n(p)/(n^p\log n)$. Its counting-process compensator is $\int G_{n,p}$. Martingale isometry up to extinction gives

$$\mathbb E\left|S_n(p)/(n^p\log n)-\int_0^\infty G_{n,p}(t)\,dt\right|^2
=\frac{1}{(\log n)^2}\int_0^\infty \mathbb E\sum_{k\ge2}(k/n)^{2p}H_{k-1}\,dt.$$

To control all tails uniformly, put $D_n=\sum_k k(k-1)/(n(n-1))$. Conditional on the observed partition, this is the fraction of ordered distinct labels still in one block, so $\mathbb E D_n(t)=e^{-t}$. The elementary inequality $k^2\le2k(k-1)$ for $k\ge2$ gives $A_{n,2}\le2D_n$. For $p\ge2$, $A_{n,p}\le A_{n,2}$. For $1<p<2$, Hölder interpolation between $\sum_{k\ge2}k/n\le1$ and $A_{n,2}$ gives $A_{n,p}\le A_{n,2}^{p-1}$. Jensen's inequality therefore gives $\mathbb E A_{n,p}(t)\le(2e^{-t})^{\min(1,p-1)}$. Since $H_{n-1}\le 2\log n$ for $n\ge2$, the martingale error above is $O(1/\log n)$ in **mean square**. Also $0\le G_{n,p}\le2A_{n,p}\le2$, so $\|G_{n,p}(t)\|_2\le2(2e^{-t})^{\min(1,p-1)/2}$. This bound is integrable in time.

At each deterministic $t$, empirical frequencies in a paintbox converge to the block frequencies. The dust-free assertion for this conservative fragmentation also follows from finiteness of the tagged log-mass at finite times. Conditional on the frequencies, the sample proportions converge in $\ell^1$ by the strong law on a countable alphabet and tail truncation. Each positive frequency $x$ has size $k/n\to x$ and $H_{k-1}/\log n\to1$. The contribution from the complement of any fixed finite set of blocks is bounded by twice its sample mass. Truncating the summation thus gives $G_{n,p}(t)\to F_p(t)=\sum_jX_j(t)^p$ almost surely, hence in $L^2$ by boundedness. Minkowski's integral inequality and the integrable time bound give $\int G_{n,p}\to\int F_p$ in $L^2$ (Fatou gives the same norm bound for $F_p$). The martingale estimate finishes the proof. Summing the mean-square errors proves the joint assertion for any finite list.

## Mixed moments on the common fragmentation

Write $a_p(u)=1-u^p-(1-u)^p>0$. A split of mass $x$ changes $F_p$ by $-x^pa_p(u)$. Symmetry of $\nu$ gives

$$\int a_p\,d\nu=\int_0^1\frac{1-u^{p-1}}{1-u}\,du=h_p.$$

Indeed, split the numerator into $u-u^p$ and $(1-u)-(1-u)^p$. For $p>1$ both are nonnegative. The displayed integrand is bounded near 1. Compensating the jumps gives the square-integrable martingale $M_p(t)=F_p(t)-1+h_p\int_0^t F_p(s)\,ds$. To justify compensation with infinitely many small splits, truncate the jump integral to finitely many large blocks and splits bounded away from 0 and 1, then pass to the limit. The expected absolute drift on any bounded time interval is bounded by $t\int a_p\,d\nu$, since $\sum_jX_j^p\le1$. The second-moment bound uses $\int a_p^2\,d\nu<\infty$ and $\sum_jX_j^{2p}\le1$. These bounds give convergence of the drift in $L^1$ and of compensated jumps in $L^2$ by the Poisson integral isometry. The conservative fragmentation has no erosion drift.

Taking expectations gives $\mathbb E F_p(t)=e^{-h_p t}$ and $\mathbb E I_p=1/h_p$. Let $c_{pq}=\int a_pa_q\,d\nu$. The expected predictable covariation is $c_{pq}\int_0^t\mathbb E F_{p+q}(s)\,ds$, because only a common split contributes. The terminal expectation is $c_{pq}/h_{p+q}$. In particular the martingales are bounded in $L^2$. Since $F_p(t)\to0$ in $L^2$ and the occupation integral converges in $L^2$, the terminal martingale is $h_p I_p-1$. Expanding $a_pa_q$ gives $c_{pq}=h_p+h_q-h_{p+q}+B(p,q)$, since the two cross terms $u^p(1-u)^q$ and $u^q(1-u)^p$ integrate together to $B(p,q)$. This proves the claimed formula and strict positivity of the variance.

The standard total cophenetic index $\Phi_n$ sums the graph depth of the branchpoint over distinct pairs of leaves, with root depth zero. Counting common ancestors gives $\Phi_n=(S_n(2)-S_n(1))/2-\binom n2$. The deterministic bound $S_n(1)\le n(n-1)$ makes both correction terms negligible after scaling by $n^2\log n$. Hence $\Phi_n/(n^2\log n)\to I_2/2$ on this coupling. Its variance tends to $1/22$, in agreement with Song.

## Verification and scope

Run `python check.py` with the versions in `requirements.txt` and compare with `checks.json`. The script computes exact mixed moments in a different way for integer exponents, using labelled finite-state split rates and two disjoint groups of tags. It checks them against a polynomial beta integral, compares the finite discrete recursions with enumeration of ordered trees and evaluates noninteger mixed constants by quadrature. Finite-size numbers are illustrations. The mean-square convergence and the real-exponent covariance are proved in the text.

The power-sum theorem concerns fixed real exponents strictly above one and finite-dimensional joint convergence. A rate uniform in the exponent and convergence of the whole process indexed by the exponent remain open here. The companion boundary proof uses a different centering at $p=1$. Run `python boundary_check.py` and compare with `boundary_checks.json` for its independent finite-tree checks and covariance integrals. [Boundary proof](entropy.md)

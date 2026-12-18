# A joint central limit theorem for clade counts in a critical beta-splitting tree

Let $N_n(k)$ be the number of vertices of the $n$-leaf critical beta-splitting tree whose descendant leaf set has size $k\ge2$. Include the root and extend the count vector by zeros for $k>n$. A tree with one leaf has zero internal vertices. The ordered root split has law $q_j(i)=j/[2H_{j-1}i(j-i)]$ for $1\le i<j$. Conditional on its two sizes the daughter trees are independent copies of the model. Write $H_r=\sum_{i=1}^r1/i$ and $Z=\zeta(2)$. These conventions agree with the discrete tree in Aldous and Janson. [Model and Open Problem 9](https://arxiv.org/abs/2303.02529v3)

**Theorem.** Define $c_k=H_{k-1}/[Z k(k-1)]$ for $k\ge2$. In the usual unweighted Hilbert space $\ell^2(\{2,3,\ldots\})$, the vector $(N_n-nc)/\sqrt n$ converges in law to a centered Gaussian element with positive trace-class covariance $\Sigma$. The finite covariance operators $\operatorname{Cov}(N_n)/n$ converge to $\Sigma$ in trace norm. Equations (2) and (4) below give all finite and limiting covariances. Every fixed bounded sequence of real weights $w$ also has a scalar CLT for $\sum_k w_kN_n(k)$, with centering $n\sum_k w_kc_k$. Its limiting variance vanishes precisely for constant weights. In particular every finite set of distinct sizes has positive definite limiting covariance.

**Related work.** The single-size and fixed-shape CLTs are Corollary 1.4 of Brandenberger, Chin and Mossel (BCM). Their occupation monotonicity is an input below. Svihla’s Corollary 2.5 treats a weighted count on the first cut where branch sizes fall at or below a fixed threshold. We count every internal vertex, including nested clades, and explicitly control the tail over all sizes. The result concerns tree topology under this probability model. [BCM](https://arxiv.org/abs/2505.24821v3) · [Svihla](https://arxiv.org/abs/2611.00347)

## 1. The joint law and its first moment

For a finite tree the joint probability generating function is determined by $F_1=1$ and
$$
F_j(z)=z_j\sum_{i=1}^{j-1}q_j(i)F_i(z)F_{j-i}(z).
\tag{1}
$$
This follows by counting the root and splitting into two independent trees. It gives the entire finite law for any chosen set of sizes by substituting one for the remaining variables.

Follow a uniformly chosen leaf from the root. Its sequence of clade sizes jumps from $j$ to $i<j$ with probability $1/[(j-i)H_{j-1}]$. Let $a(n,j)$ denote the probability of ever visiting $j$, including the starting state. Size-$j$ clades in a tree are disjoint, so $\mu_n(j)=E[N_n(j)]=n\,a(n,j)/j$. For $n\ge j$, the fixed-$j$ sequence $a(n,j)$ decreases to $a(j)=H_{j-1}/[Z(j-1)]$. We use only the pointwise limit and monotonicity for the Gaussian theorem. The optional numerical certificate also uses BCM’s explicit rate in Theorem 1.1(ii). [Occupation formula](https://arxiv.org/abs/2412.09655) · [BCM Theorem 1.1](https://arxiv.org/html/2505.24821v3)

Write $e_s=\mu_s-sc$ and let $b_j$ be the unit coordinate for size $j$. For $s\ge1$, summation by parts gives
$$
T_s=\sum_{k>s,\ k\ge2}c_k
=\frac1Z\left(\frac{H_s}{s}+\sum_{r>s}\frac1{r^2}\right).
$$
Indeed, telescope $H_{k-1}(1/(k-1)-1/k)$ and use $H_r/r\to0$. Taking $s=1$ shows $\sum_{k\ge2}c_k=1$. For $2\le k\le s$, monotonicity gives $e_s(k)\ge0$. For $k>s$, $e_s(k)=-sc_k$. The deterministic count of internal vertices is $s-1$, giving total signed error $-1$ and therefore
$$
\|e_s\|_1=2sT_s-1\le 2(H_s+1)/Z-1=O(1+\log s).
$$
The identity also holds at $s=1$. This aggregate bound controls the growing number of coordinates simultaneously.

## 2. Finite covariance, the dyadic estimate, and the limit

For $1\le i<j$ set
$$
D_j(i)=b_j+\mu_i+\mu_{j-i}-\mu_j,\qquad
G_j=\sum_i q_j(i)\,D_j(i)\otimes D_j(i).
$$
Here $u\otimes u$ is the matrix with entries $u(k)u(l)$. Each $D_j$ has zero mean under its split law, is supported in sizes at most $j$, and has $\|D_j(i)\|_1=O(1+\log j)$ uniformly in $i$ by cancellation of $ic+(j-i)c-jc$.

Reveal the split at each internal node in breadth-first order, deciding equal-position choices from the already exposed tree. There are exactly $n-1$ reveals. Conditional on the current frontier sizes, each unrevealed subtree has its size-specific original law and the subtrees are independent. The increase in the sum of already counted roots and expected counts in pending subtrees is $D_j(I)$ at a node of size $j$. The increases telescope to $N_n-\mu_n$. Martingale orthogonality and the expected count of each size give the finite identity
$$
\frac{\operatorname{Cov}(N_n)}n
=\sum_{j=2}^n\frac{a(n,j)}jG_j .
\tag{2}
$$

For a uniform estimate on its tail, group the decreasing tagged chain into $B_r=[2^r,2^{r+1})$ for integers $r\ge1$. At $j\in B_r$, the probability of a jump to at most $\lfloor j/2\rfloor$ is at least
$$
\frac{\lfloor j/2\rfloor}{(j-1)H_{j-1}}\ \ge\ \frac1{2H_{j-1}}\
\ge\ \frac1{2(1+(r+1)\log2)}.
$$
Such a jump exits $B_r$ permanently. Conditional on entry, the number of visits is bounded in tail by a geometric random variable with this success probability. This reasoning uses a lower bound on conditional exit probabilities at each visit and needs no independence assumption across visits. Thus $\sum_{j\in B_r}a(n,j)\le2(1+(r+1)\log2)$ uniformly in $n$. In particular, for $K\ge2$,
$$
\sup_n\sum_{j>K}\frac{a(n,j)}j(1+\log j)^2
=O\!\left(\frac{(1+\log K)^3}{K}\right).
\tag{3}
$$
Sum the geometric tail of $(r+1)^3/2^r$ starting at $\lfloor\log_2K\rfloor$. The same upper estimate holds with $a(j)$ by pointwise passage on finite blocks.

Each $G_j$ is positive with trace $E\|D_j(I)\|_2^2\le C(1+\log j)^2$. Apply (3) to (2), use $\|G_j\|_{\rm tr}=\operatorname{tr}G_j$, and pass to the limit at each of the finitely many remaining indices. This proves trace-norm convergence to
$$
\Sigma=\sum_{j=2}^{\infty}\frac{a(j)}jG_j
=\sum_{j=2}^{\infty}c_jG_j .
\tag{4}
$$
In particular $\operatorname{Var}N_n(j)=O(n)$ for each $j$. Together with the first-moment limit this proves $N_n(j)/n\to c_j$ in $L^2$ for each fixed $j$.

## 3. Gaussian fluctuations and tightness

Fix a bounded real weight sequence $w$ and let $t_j=\sum_i q_j(i)(\sum_k w_k D_j(i)_k)^2$. All inner sums are finite, and $0\le t_j\le C\|w\|_\infty^2(1+\log j)^2$. The predictable quadratic variation of the unnormalized projected martingale is $Q_n=\sum_j N_n(j)t_j$, since each encountered subtree size is already known immediately before its split. For fixed $K$, the first $K$ terms in $Q_n/n$ converge in $L^2$ to $\sum_{j\le K}c_jt_j$. The expected nonnegative tail is at most the right side of (3) times a constant depending on $w$. It follows that $Q_n/n\to s_w^2=\sum_jc_jt_j$ in $L^1$.

Every normalized increment is bounded in absolute value by $C\|w\|_\infty(1+\log n)/\sqrt n$. Conditional Lindeberg therefore holds. For $s_w^2>0$, the scalar martingale central limit theorem gives the centered Gaussian limit with variance $s_w^2$. When $s_w^2=0$, the second moment of the normalized martingale tends to zero. Replacing the exact mean by $n\sum w_kc_k$ changes the normalized variable by at most $\|w\|_\infty\|e_n\|_1/\sqrt n=o(1)$. [Martingale CLT, Theorem 4](https://galton.uchicago.edu/~lalley/Courses/383/Lindeberg.pdf)

For vectors, let $P_K$ project onto sizes through $K$. The scalar theorem and Cramér–Wold give joint Gaussian limits in each finite projection. By the support of $D_j$ and (3),
$$
\sup_n E\left\|(1-P_K)(N_n-\mu_n)/\sqrt n\right\|_2^2
\le C(1+\log K)^3/K .
$$
There exists a centered Gaussian element in $\ell^2$ with covariance $\Sigma$, because $\Sigma$ is positive trace-class. Its projected tails tend to zero in second moment. For a bounded 1-Lipschitz test function, insert $P_K$ on both the normalized vectors and the candidate Gaussian, take $n\to\infty$ in finite dimension, then let $K\to\infty$ using these two tail estimates. This proves weak convergence in $\ell^2$. The deterministic centering shift tends to zero in $\ell^2$ by the same $\ell^1$ bound.

## 4. Exactly which scores are degenerate?

Suppose $s_w^2=0$. Every $c_j$ is positive and every split has positive probability, so every projected $D_j(i)$ is zero. Write $f_j=E[\sum_k w_kN_j(k)]$. Then $f_1=0$ and $f_j=w_j+f_i+f_{j-i}$ for every split. For $j\ge4$, comparing $1+(j-1)$ and $2+(j-2)$ gives $f_{j-1}-f_{j-2}=f_2$. Together with $f_1=0$ and $f_2-f_1=f_2$, this shows $f_j=(j-1)f_2$ at every size. Substitution back gives $w_j=f_2$ for every $j\ge2$. Conversely any constant $w$ counts a fixed multiple of the $n-1$ internal vertices and its variance is zero. A finite-support constant weight has to be zero, proving positive definiteness on every finite set. Among $\ell^2$ test vectors the nullspace is also trivial.

## 5. A certified example

To evaluate the $(2,3)$ entry, put $U_j(k)=\mu_j(k)/j$, with $U_0=0$. For given $k,l$, one split gives
$$
E[(\mu_I(k)+\mu_{j-I}(k))(\mu_I(l)+\mu_{j-I}(l))]
=\frac j{H_{j-1}}\left[
\sum_{i=1}^{j-1}\frac{iU_i(k)U_i(l)}{j-i}
+\sum_{i=1}^{j-1}U_i(k)U_{j-i}(l)\right].
$$
Subtract $(\mu_j(k)-b_j(k))(\mu_j(l)-b_j(l))$ to obtain $G_j(k,l)$. The two sums and the tagged-chain recursion are evaluated with outward-enclosing Arb polynomial arithmetic at 128-bit precision. We retain the first 65,536 terms of (4). [FLINT ball-polynomial arithmetic](https://flintlib.org/doc/arb_poly.html)

For $k=2,3$ and $s\ge16k$, BCM Theorem 1.1(ii) gives
$$
0\le e_s(k)\le (2/\log2)\,s/(s-k)\le (2/\log2)(16/15)<3.1.
$$
The program encloses all smaller errors and verifies $-1<e_s(k)<3.1$. When $j>65{,}536$, at most one child has fewer than $k$ leaves. The other has nonnegative error by monotonicity. Hence the sum of the two errors lies between $-1$ and $6.2$. A variable within an interval of length 7.2 has variance at most $7.2^2/4$ (center its squared deviation at the interval midpoint). Cauchy–Schwarz gives the same absolute bound on the local covariance. Multiplying by $T_{65536}$ rigorously bounds the absolute infinite remainder by 0.001523. The diagonal remainders are additionally nonnegative. The resulting limiting pair/triple covariance per leaf lies strictly between −0.015703 and −0.012656. [Outward-enclosed terms and tail](results/certified-covariances.json)

The Lean file checks the geometric-survival bound, finite harmonic summation by parts, and the characterization of deterministic split scores. The martingale limit theorem and the assembly of the infinite-dimensional argument are proved in the text above. Exact enumeration separately verifies (1) and (2) through 13 leaves. [Finite checks](results/exact-checks.json)

A companion calculation treats distinct clade sizes that grow with the tree. It gives their joint laws on the scale of their own means and variances. [Growing-size count theorem and proof](./growing-counts.md)

The number of different sizes present in one tree grows as $\sqrt{3n\log n/\pi}$. Half of the represented sizes occur once in the limit. A global frequency law also determines the transition for powers of these multiplicities. [Size diversity, finite spectra and proof](./size-spectrum.md)

The growing-dimensional count approximation gives logarithmic bounds on the first absent clade leaf count and local limits for runs of represented sizes. The 128-leaf interquartile range of the first absence is 12–17 leaves. [Proof and independent finite checks](./first-absent.md)

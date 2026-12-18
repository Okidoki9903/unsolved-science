# The drawn width profile of a critical beta-splitting cladogram

The finite-size analysis proves that every normalized mean width increases to its limit. Expected length per leaf does so strictly. The squared-logarithmic bound on total mean bias is optimal along a sequence of tree sizes, and the limiting length per leaf lies in $[4.863157,4.890051]$. [Finite-size proof and reproducible enclosure](./finite-means.md)

Let $T_n$ be the discrete critical beta-splitting tree on $n$ leaves. Place each vertex at the height of its descendant subtree, with leaves at zero. Let $W_n(h)$ count vertical edges crossing the open interval $(h,h+1)$, for integers $h\ge0$, and let $\ell(T_n)=\sum_h W_n(h)$. These observables use only the rooted shape. The ordered split law at $k$ leaves is $q(k,i)=k/[2H_{k-1}i(k-i)]$, where $H_j=\sum_{u=1}^j1/u$. [Aldous and Janson, §6.1.1, Open Problems 14–15](https://arxiv.org/html/2303.02529v3#S6.SS1)

**Prior result.** Shmalo proved $\mathbb E\ell(T_n)/n\to\lambda$, with $4.800<\lambda<5.372$. His introduction asks whether the *random* length per leaf concentrates and leaves the width profile open. We use his mean theorem and his height-series expression for $\lambda$. [Shmalo, Theorem 1.1 and Remark 4.1](https://zenodo.org/records/23329419)

**Results.** Write $D_k$ for the discrete height of $T_k$, and $f_k=H_{k-1}/[\zeta(2)k(k-1)]$, $k\ge2$. Then

$$
w_h=\sum_{k\ge2} f_k\,\mathbb P(D_k>h),\qquad
\mathbb E\sum_{h\ge0}\left|W_n(h)/n-w_h\right|\longrightarrow0.
$$

In particular $\ell(T_n)/n\to\lambda$ in mean absolute error and in probability. The high-level width obeys $-\log w_h\sim\sqrt{h/C_{\rm ht}}$, with a certified coefficient between 1.01247627 and 1.01247628. A clade counted above level $h$ has $\log K/\sqrt h\to1/\sqrt{C_{\rm ht}}$ in conditional probability. [High-level width proof](./width-tail.md) For every fixed $d\ge1$, the first $d$ positive-height widths, centered at $nw_h$ and divided by $\sqrt n$, converge jointly to a Gaussian vector with positive definite covariance. We give its covariance in terms of the splitting law and a positive lower bound on the variance per leaf of the total length. A subsequent variance estimate extends these results to a Gaussian limit in $\ell^1$ for all centered heights at once and a nondegenerate central limit theorem for the total length. [Full fluctuation proof](./fluctuations.md)

For one finite tree, the relative error across all levels up to any fixed fraction below the leading tree height tends to zero almost surely in the growth coupling. The high-level variance per leaf has the same decay exponent as the limiting width. [Growing-level proof and exact moment checks](./moving-width.md)

If the observation level increases with the leaf count while staying below this height scale by a fixed fraction, the widths also have a normal limit on their own smaller standard-deviation scale. [Moving-level normal law and block checks](./moving-clt.md)

For a fixed number of distinct positive subcritical height fractions, the individual standardized widths on the same tree converge to independent standard normals. A bound on how one lower subtree can change many upper clades controls their dependence. The largest positive and negative standardized deviations both diverge in probability on every positive-length interval of such fractions. [Joint law, cross-moment recursion and exact checks](./joint-levels.md)

At arbitrary positive observation levels below a fixed subcritical height fraction, the joint Gaussian approximation uses the exact finite covariance. It covers fixed, adjacent and repeated heights. The fluctuations at distinct positive height fractions are also asymptotically independent of the limiting total-length fluctuation. [Covariance-matched joint law and common-cut checks](./nearby-levels.md)

## 1. Cutting the drawing at a fixed height

For a finite tree $T$ put $N_>(T,h)=\#\{v\text{ internal}:D(T_v)>h\}$ and let $S_h(T)$ count the other internal vertices. The tall vertices, when present, form a rooted binary skeleton whose external boundary consists of its crossing edges. A skeleton with $r$ internal vertices has $r+1$ boundary edges, including the case of a single tall root. With no tall vertex there are no crossings. Consequently

$$
W(T,h)=N_>(T,h)+\mathbf1_{\{D(T)>h\}}.
$$

For $n>2^h$ the root is necessarily tall, so $W_n(h)=n-S_h(T_n)$. Every clade of height at most $h$ has size at most $2^h$. Thus $S_h$ is a sum of finitely many fixed-shape counts. The attached Lean proof derives both identities directly by counting individual parent–child edge crossings.

For each fixed $k\ge2$, the expected number of size-$k$ clades divided by $n$ tends to $f_k$. Their conditional shape law is $T_k$. The variance of the count of each fixed shape is $O(n)$. These are published fringe results. They show that each of the finitely many normalized counts in $S_h/n$ converges in $L^2$ to its mean limit. Since $\sum_{k\ge2}f_k=1$, we obtain the equivalent finite formula

$$
w_h=1-\sum_{k=2}^{2^h} f_k \mathbb P(D_k\le h).
$$

The normalization follows by summation by parts, or by writing $H_{k-1}$ as a sum and telescoping $1/[k(k-1)]$. In particular $w_0=1$, $w_1=1-1/[2\zeta(2)]$, and $w_2=1-19/[24\zeta(2)]$. The size-four balanced tree contributes the last $1/24$ in the third formula. [Aldous and Janson, Theorem 18](https://arxiv.org/abs/2303.02529) · [Brandenberger, Chin and Mossel, Corollary 1.4 on fixed shapes](https://arxiv.org/abs/2505.24821)

Tonelli's theorem gives $\sum_h w_h=\sum_k f_k\mathbb E D_k=\lambda$ by Shmalo's Remark 4.1. For any cutoff $b$, use fixed-coordinate convergence through $b$. Above $b$, the expected absolute difference is bounded by the sum of the two masses. The limsup of this bound is $2\sum_{h>b}w_h$ by Shmalo's mean theorem. Sending $b$ to infinity proves the asserted $L^1(\ell^1)$ convergence. Summing the coordinates proves concentration of the total length. [Shmalo's two expressions for the mean](https://doi.org/10.13140/RG.2.2.21366.36162)

## 2. Tail of the limiting profile

Let $C_{\rm ht}$ be Ma's constant in $D_k/\log^2 k\to C_{\rm ht}$ in probability. The following elementary bounds precede the exact rate.

$$
\frac1{\sqrt2}\ \le\ \liminf_{h\to\infty}\frac{-\log w_h}{\sqrt h}
\ \le\ \limsup_{h\to\infty}\frac{-\log w_h}{\sqrt h}
\ \le\ \frac1{\sqrt{C_{\rm ht}}}.
$$

For the first inequality, trace a uniform leaf through its ancestral sizes $J_t$, holding the chain at one once reached. From state $j\ge2$ the next state is $u<j$ with probability $1/[(j-u)H_{j-1}]$. Hence $\mathbb E[J_{t+1}-1\mid J_t=j]=(j-1)(1-1/H_{j-1})$. Starting from $k$, iteration and a union bound over all leaves give $\mathbb P(D_k>h)\le k(k-1)\exp(-h/H_{k-1})$. The probability that any leaf is still in a nonsingleton clade at step $h$ bounds the height event, with equality before applying the union bound.

Split the width sum at $K=\lfloor\exp(\sqrt{h/2})\rfloor$. The contribution below or at $K$ is at most $K H_K\exp(-h/H_K)/\zeta(2)$, since $f_k k(k-1)=H_{k-1}/\zeta(2)$. The remaining mass is at most

$$
\sum_{k>K} f_k=\frac1{\zeta(2)}\left(\frac{H_K}{K}+\sum_{j>K}\frac1{j^2}\right).
$$

Both bounds have logarithm at most $-\sqrt{h/2}+o(\sqrt h)$. Conversely, fix $A>1/\sqrt{C_{\rm ht}}$. For all sufficiently large $h$ and every $k>\exp(A\sqrt h)$, Ma's result gives $\mathbb P(D_k>h)\ge 1/2$, since $h/(\log k)^2\le1/A^2<C_{\rm ht}$. Half the displayed tail mass gives $\limsup(-\log w_h)/\sqrt h\le A$. Let $A$ decrease to $1/\sqrt{C_{\rm ht}}$. A uniform rare-height estimate closes the gap and identifies the conditional sizes of the contributing clades. [Sharp rate and proof](./width-tail.md) [Ma, discrete height theorem](https://arxiv.org/abs/2609.14329)

## 3. Fixed-height fluctuations and the covariance

Fix heights $1,\ldots,d$, take $M=\max(2^d,6,d+2)$, and stop each descending branch the first time its size is at most $M$. Let $B_{n,j}$ count boundary blocks of size $j$. For $n>M$, all skeleton vertices above these blocks are too tall to contribute to $\mathbf S=(S_1,\ldots,S_d)$. Conditional on the exposed skeleton the blocks are independent trees with their indicated sizes. Put $\mathbf u_j=\mathbb E\mathbf S(T_j)$, $V_j=\operatorname{Cov}(\mathbf S(T_j))$, for $j\le M$. Define $f_1=1$. The boundary frequencies satisfy $B_{n,j}/n\to\beta_j$ in $L^2$, where

$$
\beta_j=f_j-\sum_{k=j+1}^M2f_kq(k,j)>0.
$$

Indeed, from all size-$j$ clades remove those whose parent has size at most $M$. This subtracts a finite sum of fixed-shape counts, counting both children when appropriate. Each limit is positive because size-$(2M+1)$ clades have positive limiting frequency and can have a child of size $j$. Their size-$j$ children are boundary blocks.

For $k>M$ extend $\mathbf u_k=\sum_i q(k,i)(\mathbf u_i+\mathbf u_{k-i})$. This is the mean of $\mathbf S(T_k)$. Let $C_k=\operatorname{Cov}_{I\sim q(k,\cdot)}(\mathbf u_I+\mathbf u_{k-I})$. The covariance per leaf of the widths converges to

$$
\Sigma=\sum_{j=1}^M\beta_j V_j + \sum_{k>M}f_k C_k.
$$

To see this, first replace the random marks at every boundary block by their mean vector. The resulting sum of deterministic weights has zero variance on a single boundary block. At a split above the boundary, the law of total covariance adds $C_k$ to the expected covariances of the two children. Iteration gives the expected sum of these tolls over all clades larger than $M$. Restoring the independent boundary marks adds precisely $\sum_j\mathbb E B_{n,j} V_j$. Svihla's Lemma 8 for linear combinations of boundary counts gives $\mathbf u_k=k\mathbf b+O(1)$ componentwise, where $\mathbf b=(1-w_1,\ldots,1-w_d)$ by §1. Hence $C_k$ is uniformly bounded. For any $K$, the expected mass per leaf of clades of sizes above $K$ tends to $1-\sum_{j=2}^K f_j$, since the total is $(n-1)/n$. This tends to zero as $K$ increases, justifying the absolutely convergent covariance series. [Svihla, Corollary 6 and Lemmas 8–9](https://arxiv.org/html/2611.00347v1#S2)

For any fixed real projection vector $\mathbf z$, center and divide by $\sqrt n$. The sum of the mean boundary marks converges to a centered Gaussian by Svihla's Corollary 6 for the weights $\mathbf z\cdot\mathbf u_j$, with variance given by the projected skeleton series above. If that series is zero, the centered sum converges to zero in $L^2$. Conditional on the skeleton, the residual marks are independent, centered, and uniformly bounded because $M$ is fixed. At a fixed Fourier argument $t$, their conditional characteristic function is

$$
\exp\!\left(-\frac{t^2}{2n}\sum_{j=1}^M B_{n,j}\,\mathbf z^\mathsf{T}V_j\mathbf z
+O(n^{-1/2})\right).
$$

The estimate follows by Taylor expansion of each characteristic function and its logarithm, since there are at most $n$ terms. It converges in $L^1$ to a constant by the boundary law of large numbers and boundedness of characteristic functions. Multiply by the skeleton's centered phase (of modulus one) and take expectations. The two limiting variances add. Cramér–Wold gives the joint Gaussian law. Passing from $\mathbf S$ to the widths reverses the centered sign and preserves the covariance. The $O(1)$ mean error from Lemma 8 permits centering at $n(w_1,\ldots,w_d)$.

**Why every positive-height direction fluctuates.** Each positive-probability boundary size provides an independent source of variation. At six leaves compare the root joins of a cherry with a balanced size-four tree, and of two size-three trees. Their short-count vectors differ by the first coordinate unit vector. At four leaves the balanced tree and the comb differ by one in each of the first two short counts and by zero thereafter. Wrap both in $r$ successive joins with a single leaf. The first original tree has height two, the second three, so each wrap extends this prefix of ones by one. For $d\ge2$, take $r=0,\ldots,d-2$. These prefix vectors together with the first unit vector span all $d$ coordinates. The six-leaf witness suffices at $d=1$. All witness sizes are at most $M$ and both members of each pair have positive probability. For every nonzero projection there is a $j$ with $\mathbf z^\mathsf{T}V_j\mathbf z>0$. Thus even the boundary part of $\Sigma$ is positive definite.

## 4. Total-length variance

Use the size-six boundary. Condition on its skeleton and the height of every boundary block. These determine all heights above the boundary, hence all edge lengths outside the blocks. The interior drawings are conditionally independent. Put $v_6=\mathbb E\operatorname{Var}(\ell(T_6)\mid D_6)$. The two six-leaf witnesses above both have height three and have drawn lengths 11 and 12. Thus $v_6>0$. All size-six clades are boundary blocks, so total variance gives

$$
\liminf_{n\to\infty}\frac{\operatorname{Var}\ell(T_n)}{n}\ \ge\ f_6 v_6>0.
$$

The exact enumeration gives $v_6=540/9727$. Since $H_5=137/60$, the lower bound is $3/[710\zeta(2)]$. The estimate on large clades needed to pass from fixed heights to length fluctuations is supplied in the companion proof. The results describe model trees drawn according to the survey's convention. [Full fluctuation proof, §2](./fluctuations.md)

## Reproduction

Run the standard-library Python program from this directory and compare its output with the saved results.

~~~sh
python check_width.py > replay.json
cmp replay.json checks.json
python check_fluctuations.py | cmp - fluctuation-checks.json
python check_tail.py | cmp - tail-checks.json
python check_moving_width.py | cmp - moving-width-checks.json
python check_moving_clt.py | cmp - moving-clt-checks.json
python check_joint_levels.py | cmp - joint-level-checks.json
python check_joint_blocks.py | cmp - joint-block-checks.json
~~~

The enumeration covers all 6,918 ordered trees with one through ten leaves. It measures crossings edge by edge and compares the height distribution against a separate recursion on sizes. For a size-four boundary and the first two positive heights, it checks the conditional means, variances and covariance for every boundary skeleton through ten leaves. All checks use rational arithmetic. The analytic convergence arguments above are written proofs. Lean checks the all-tree edge-cut and complement identities from §1. From the repository root, with Lean 4.36.0 on PATH, run the following.

~~~sh
python tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/ARXB-30006/artifacts/rickydash-drawn-width/Width.lean
~~~

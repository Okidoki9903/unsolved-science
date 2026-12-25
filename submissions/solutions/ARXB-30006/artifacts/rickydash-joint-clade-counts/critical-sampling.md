# Sampling clade sizes at the critical multiplicity power

In a discrete critical beta-splitting tree, choose a represented internal clade size with probability proportional to the square root of its number of occurrences. On the log scale the typical selected size is spread between 1 and the square root of the number of leaves. Its count has an independent Gaussian fluctuation after centering at the appropriate size-specific intensity. Rare large clades contribute a positive constant to the average absolute fluctuation.

## Model and statements

A tree with $s$ leaves splits into ordered child sizes $i,s-i$ with probability $s/[2H_{s-1}i(s-i)]$, and the children then split independently. Here $H_k=\sum_{i=1}^k 1/i$. Put $\zeta=\zeta(2)=\pi^2/6$. In a tree $T_n$ with $n$ leaves, $N_j$ counts all vertices subtending $j$ leaves, including the root when $j=n$. All sums below use $2\le j\le n$. Define
$$
 L=\log n,\quad A=\sqrt n\,L^{3/2},\quad
 \lambda_j=\frac{nH_{j-1}}{\zeta j(j-1)},\quad
 m=\lfloor\sqrt{nL}\rfloor,\quad b_L=\frac{\log m}{L},\quad
 \ell=\frac{\log L}{L}.
$$
For a real $t$, write $S_n(t)=\sum_{j:N_j>0}\sqrt{N_j}\,e^{t\log N_j/L}$. This is the power sum for exponent $1/2+t/L$. Given the realized tree, draw a size $J$ with probabilities equal to the summands divided by $S_n(t)$. Define its marks by
$$
 X_j=\frac{\log j}{L},\quad Y_j=\frac{\log N_j}{L},\quad
 U_j=\log\frac{j^2N_j}{nL},\quad Z_j=\frac{N_j-\lambda_j}{\sqrt{\lambda_j}} .
$$
Only positive counts contribute to expressions involving their logarithms. Let
$$
 F(t)=\int_0^{1/2} e^{t(1-2x)}\sqrt{x/\zeta}\,dx .
$$

1. For fixed $t$, the conditional distribution of $(X_J,Y_J,U_J,Z_J)$ converges weakly in probability, over the tree law, to
   $$(X,1-2X,\log(X/\zeta),G).$$
   Here $X$ has density $e^{t(1-2x)}\sqrt{x/\zeta}/F(t)$ on $(0,1/2)$, and $G$ is an independent standard normal. For each fixed $T$, the supremum over $|t|\le T$ of the bounded-Lipschitz distance converges to zero in every finite $L^p$, $p\ge1$. At $t=0$, $1-2X$ has the $\operatorname{Beta}(1,3/2)$ law, with $\mathbb EX=3/10$ and $\mathbb E(1-2X)=2/5$.
2. Omitting the normal mark, the **unnormalized** square-root-weighted measure divided by $A$ is within $O(1/L)$ in expected bounded-Lipschitz distance of the moving measure
   $$
   \nu_L=\int_0^{b_L}\sqrt{x/\zeta}\,
      \delta_{(x,\,1-2x+\ell+L^{-1}\log(x/\zeta),\,\log(x/\zeta))}\,dx .
   \tag{1}
   $$
   Its expected distance to the fixed unnormalized limit is $O(\ell)$. In the ordinary tree followed by the square-root draw, the conditional mean of $\min(1,|\log(J^2N_J\zeta/(n\log J))|)$ is $O_{L^1}(1/L)$.
3. Uniformly over $|t|\le T$, with the expected supremum of the remainder bounded by $C_T/L$,
   $$
    \frac{S_n(t)}{A}
       =F(t)+\ell\left(tF(t)+\frac{1}{2\sqrt{2\zeta}}\right)+O_{L^1,T}(1/L).
   \tag{2}
   $$
   Thus $F(0)=1/(3\sqrt{2\zeta})$. The first absolute moment and the ranges of powers for which the normal approximation transfers to moments are proved in the companion note. [Absolute moments and the tagged-leaf contribution](./critical-moments.md)

The starting inputs are the signed approximation to the mean, the variance bound and the two-coordinate growing-size normal limit. The earlier power theorem identifies the leading scalar value at $t=0$. The weighted law of the size sampled inside a single tree, its noise mark, the varying-power correction and the escaped absolute moment use additional arguments below. The original question is about size counts in one critical tree. Known fixed-size limits and the classical theory of independent occupancy schemes provide context. [Aldous and Janson, Open Problem 9](https://arxiv.org/html/2303.02529v3#S4.SS8) · [Brandenberger, Chin and Mossel](https://arxiv.org/abs/2505.24821) · [Gnedin, Hansen and Pitman](https://doi.org/10.1214/07-PS092) · [Prior fixed-power result, equation (6)](./size-spectrum.md) · [Growing sizes, equations (1) and (4)](./growing-counts.md)

## Approximating the random weights and locations

Use the supremum over functions bounded by one with Lipschitz constant at most one for the sum metric. Write $M_j=\mathbb E N_j$. For $n\ge8j$, the signed occupation estimate gives $M_j=\lambda_j+O(H_j/j)$ and $M_j\asymp\lambda_j$. The moving-size variance estimate gives $\operatorname{Var}N_j\le C M_j$, with the finitely many smaller fixed sizes covered by the fixed-size bounds. The sequence $H_{j-1}/[j(j-1)]$ decreases, as follows on using $H_j=H_{j-1}+1/j$. As $\lambda_m\to1/(2\zeta)$, for $j\le m$ and sufficiently large $n$ we have
$$
 \mathbb EZ_j^2\le C,\qquad
 \mathbb E|\sqrt{N_j}-\sqrt{\lambda_j}|\le\mathbb E|Z_j|\le C .
$$
For $j>m$, $\sqrt{N_j}\le N_j$ and the expected total number of clades above $m$ is at most $nH_m/m=O(\sqrt{nL})$. Each of these estimates allows an error $O(1/L)$ after summation and division by $A$. [Variance, mean and tail inputs](./growing-counts.md) · [Signed occupation proof](https://github.com/RickyDash/unsolved-science/blob/be3e550231dd11ebc9f5be669be02800e30e3e20/submissions/solutions/ARXB-30006/artifacts/rickydash-uniform-occupation/proof.md)

For each fixed $x,j,z$ and each bounded-Lipschitz test $f$, the map
$$
 a\longmapsto a f\!\left(x,2\log a/L,\log(j^2a^2/(nL)),z\right)
$$
is uniformly Lipschitz on $a>0$ and extends by zero at $a=0$. Indeed for $a\ge b>0$ the two changing arguments cost at most $(2+2/L)b\log(a/b)\le(2+2/L)(a-b)$, in addition to the change in the weight. We can therefore replace $a=\sqrt{N_j}$ by $\sqrt{\lambda_j}$ at total expected error $O(1/L)$ for $j\le m$. This also works with the original value of $Z_j$ held fixed. The bounds apply simultaneously to every unit test.

Write $x_j=\log j/L$. Since $H_{j-1}=\log j+O(1)$,
$$
 \sqrt{\lambda_j}=\sqrt{n/\zeta}\,\frac{\sqrt{\log j}}j
     (1+O(1/\log j)),\qquad
 \log\frac{j^2\lambda_j}{nL}=\log(x_j/\zeta)+O(1/\log j).
$$
The other log coordinate obeys $Y=1-2x_j+\ell+U/L$ exactly. The combined normalized error is $O(L^{-3/2}\sum_{2\le j\le m}1/[j\sqrt{\log j}])=O(1/L)$. At the same cost the fine discrepancy in part 2 is concentrated at zero. For that assertion apply the Lipschitz argument in $a$ to the test $\min(1,|U-\log(x_j/\zeta)|)$ at each fixed $j$. Normalization by $S_n(0)$ costs at most a constant on $S_n(0)/A\ge\nu_L(1)/2$. The other event has probability $O(1/L)$ by the mass estimate, and the conditional mean there is at most one.

For the three-coordinate result, integrate the deterministic sum over intervals $[j,j+1]$ in the size variable. Over one interval the relative change of $\sqrt{\log j}/j$ is $O(1/j)$, the change of $x_j$ is $O(1/(jL))$, and the change of $\log x_j$ is $O(1/(j\log j))$. The total normalized quadrature error is $O(L^{-3/2}\sum_{j\ge2}\sqrt{\log j}/j^2)$. The omitted lower interval in $x$ has mass $O(L^{-3/2})$, and either choice of the final mesh endpoint changes the same bound by at most that order. Substitution $x=\log s/L$ now gives (1). Shifting the second coordinate to $1-2x$ costs $O(\ell)$ because $\sqrt{x}|\log x|$ is integrable at zero. The moving upper endpoint differs from $1/2$ by $O(\ell)$.

To obtain (2), apply (1) to $e^{t c(Y)}$ with $c(y)=\min(1,\max(0,y))$. On the observed sizes $c(Y)=Y$. These tests have uniformly bounded norm for $|t|\le T$. Dropping the term $\log(x/\zeta)/L$ inside the clipping costs $O_T(1/L)$ under the integral. The resulting argument $1-2x+\ell$ is nonnegative on $[0,b_L]$ and exceeds one only at $x<\ell/2$, a region of mass $O(\ell^{3/2})=o(1/L)$. Expand $e^{t\ell}$ and use $b_L=1/2+\ell/2+O(1/(mL))$. The integrand at $x=1/2$ is $1/\sqrt{2\zeta}$ for every $t$. The Taylor remainder $O_T(\ell^2)$ is $o(1/L)$, proving the stated correction.

## The Gaussian mark for a size drawn inside one tree

Fix $0<\delta<1/4$ and use $n^\delta\le j\le n^{1/2-\delta}$. After the weight replacement, $w_j=\sqrt{\lambda_j}/A$ is deterministic. On this interval the other three arguments converge uniformly to $(x_j,1-2x_j,\log(x_j/\zeta))$. For a fixed bounded-Lipschitz test of all four arguments, let $h(x,z)$ denote its value at the limiting first three and last argument $z$.

Two distinct sizes in one dyadic block have ratio at most two. Throughout the chosen interval the smallest size and the smallest intensity both tend to infinity. The one- and two-size limit theorems imply, uniformly within these blocks, that $\mathbb E h(x_j,Z_j)-\mathbb E h(x_j,G)=o(1)$ and the covariance of $h(x_j,Z_j), h(x_k,Z_k)$ at distinct indices is $o(1)$. Indeed on any putative countersequence one can take a subsequence where the two $x$ coordinates converge in the compact interior interval. The uniform Lipschitz bound there permits replacing them by their limits. The two-coordinate theorem then yields independent normals. The change from $M_j$ to $\lambda_j$ in the centering and scale is uniform by the signed mean bound. [Two-coordinate theorem and its hypotheses](./growing-counts.md)

In a block $B$ the centered weighted sum has $L^2$ norm at most
$$
 C\left(\sum_{j\in B}w_j^2\right)^{1/2}+
 o(1)\sum_{j\in B}w_j .
$$
Take the triangle inequality across blocks. There are $O(L)$ blocks, $\sum w_j=O(1)$ and $\max w_j=O(n^{-\delta}/L)$ on the interior. Cauchy–Schwarz bounds the sum of the first terms by $O(n^{-\delta/2})$. This only uses joint limits for sizes that fit in one block. Riemann summation gives the desired integral against $G$. The discarded endpoints cost $O(\delta^{3/2}+\delta)+o(1)$ in expected mass by the deterministic weight comparison and the bound above $m$. Let $\delta\downarrow0$.

For each bounded test this proves convergence in probability to the asserted integral. A countable convergence-determining family and the subsequence criterion give weak convergence in probability of the measures. Division by the total mass is valid since $S_n(0)/A\to F(0)>0$. Tilting by $e^{tY}$ is a bounded continuous change of measure on $0\le Y\le1$. On any compact $t$ interval both the limiting and empirical normalized integrals are uniformly Lipschitz in $t$, also uniformly over the unit tests. A finite mesh in $t$ gives the uniform assertion. The normalized bounded-Lipschitz distance is bounded, which upgrades convergence in probability to every fixed finite moment norm.

## Finite checks and scope

At 18 leaves the ordinary tree followed by the square-root draw gives $\mathbb E X_J=0.5884452547$ and $\mathbb E Y_J=0.2109282751$ to ten decimal places up to the certified last-place interval. The probability of a nonpositive residual is between 0.1975966592 and 0.1975966593. Reweighting the trees themselves by $S_n(0)$ gives a different probability between 0.2014523586 and 0.2014523587. The exact distribution of the whole count vector was checked against a separate enumeration over 67,390 unordered topologies at 8, 12, 16 and 18 leaves. The original split probabilities, including orientation multiplicities, are retained in both computations.

At 256 leaves the normalized expected mass for $t=0$ is 0.399199553 to the displayed precision, compared with the two-term value 0.268930205 and the limit 0.183776298. For $t=2$ the corresponding two-term value is about 0.847704 and the exact finite expectation is about 0.840795. Twelve finite power sums were checked by independent marked-subset inversion. These comparisons give no finite threshold for the Gaussian or moment approximations. The claims apply to this discrete critical split law. The asymptotics and their imported probabilistic inputs are written arguments for expert review. [Finite certificates](./results/critical-sampling.json) · [Independent verification](./results/critical-sampling-verification.json) · [Absolute moments and Lean scope](./critical-moments.md)

~~~sh
python -m pip install -r requirements.txt
python critical_sampling.py > replay-critical-sampling.json
python verify_critical_sampling.py replay-critical-sampling.json > replay-critical-sampling-verification.json
cmp replay-critical-sampling.json results/critical-sampling.json
cmp replay-critical-sampling-verification.json results/critical-sampling-verification.json
~~~

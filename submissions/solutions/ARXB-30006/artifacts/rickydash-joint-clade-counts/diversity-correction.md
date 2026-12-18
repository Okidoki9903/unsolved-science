# How many distinct clade sizes does a finite tree represent?

A critical beta-splitting tree with 1,024 leaves contains **103.5882 distinct internal clade sizes on average**. The leading asymptotic gives 82.3282. Including the first logarithmic correction gives 105.2704. The calculation below identifies that correction for arbitrary large trees, and gives separate corrections for sizes occurring once, twice, or any fixed number of times. Here a clade's size is its number of descendant leaves. Each represented size counts once, including the root size.

Let $N_{n,j}$ count size-$j$ clades, $D_n=\sum_{j=2}^n{\bf1}_{\{N_{n,j}>0\}}$, and $K_{n,r}=\sum_{j=2}^n{\bf1}_{\{N_{n,j}=r\}}$ for $r\ge1$. Write $L=\log n$, $z=\zeta(2)=\pi^2/6$ and $\gamma$ for Euler's constant. We prove
$$
 \mathbb E D_n=\sqrt{\frac{3nL}{\pi}}\left[
 1+\frac{\log L+3\gamma+\log(2/z)}{2L}
 +O\!\left(\frac{(\log L)^2}{L^2}\right)\right]. \tag{1}
$$
The singleton and doubleton ratios of expectations satisfy
$$
 \frac{\mathbb E K_{n,1}}{\mathbb E D_n}
 =\tfrac12+\frac{1}{2L}+O\!\left(\frac{\log L}{L^2}\right),\qquad
 \frac{\mathbb E K_{n,2}}{\mathbb E D_n}
 =\tfrac18+O(L^{-2}). \tag{2}
$$
Equation (9) gives the expected multiplicity vector to every fixed logarithmic order, with its error summed over all multiplicities. The earlier result gave the leading term and convergence of the realized within-tree proportions. Equations (1) and (2) concern expectations. The standard deviation of $D_n$ has since been bounded to power exponent one quarter. [Variance proof](./diversity-variance.md) The correction for the random ratio $K_{n,1}/D_n$ and the first nonzero correction for $K_{n,2}/D_n$ are now proved in every fixed $L^p$. A centered limit distribution remains open. [Ordinary-tree multiplicity fractions](./multiplicity-ratios.md) [Earlier size-spectrum theorem](./size-spectrum.md) · [Aldous and Janson, Open Problem 9](https://arxiv.org/html/2303.02529v3#S4.SS8)

## Comparing one dependent tree with Poisson intensities

Set $H_j=\sum_{i=1}^j1/i$ and $\phi_j=H_{j-1}/[zj(j-1)]$. For a fixed target $j$, let $m_s=\mathbb E N_{s,j}$, $x_s=s\phi_j$ and $e_s=m_s-x_s$. The oriented root split has probability $q_s(i)=s/[2H_{s-1}i(s-i)]$, and the two subtrees evolve independently conditional on their sizes. We use the signed occupation estimate
$$
 0\le e_s\le\frac{sH_{j-1}}{8j(s-j)}\quad(s>j). \tag{3}
$$
Its written proof reduces the bound to the published finite harmonic-descent formula. Hence $\mathbb E N_{n,s}\lesssim nH_s/s^2$ when $n\ge2s\ge4$, while $N_{n,1}=n$. We also use $\mathbb E\sum_{s>T}N_{n,s}\le nH_T/T$ for $1\le T<n$, from induction on the root split. [Primary finite occupation formula](https://arxiv.org/abs/2412.12319) · [Proof of (3)](https://github.com/RickyDash/unsolved-science/blob/be3e550231dd11ebc9f5be669be02800e30e3e20/submissions/solutions/ARXB-30006/artifacts/rickydash-uniform-occupation/proof.md) · [Large-clade estimate](https://github.com/RickyDash/unsolved-science/blob/1ef3553aaea0b21f524929ca345b325608c668f0/submissions/solutions/ARXB-30006/artifacts/rickydash-largest-repeated-clade/occupation-moments.md)

**Marginal count bound.** Uniformly for integers $j\ge2$, $n\ge8j$,
$$
 d_{\rm TV}(\mathcal L(N_{n,j}),{\rm Pois}(m_n))\le C nH_j^4/j^3. \tag{4}
$$
At $j\asymp\sqrt{n\log n}$ this is $O((\log n)^{5/2}/\sqrt n)$. Earlier joint bounds gave $O(1/\log n)$ there. Equation (4) controls one marginal and is sufficient to add up its contribution across sizes.

To prove (4), write $P_x$ for the Poisson law, $\Delta=\delta_1-\delta_0$, and $*$ for convolution on the nonnegative integers. Introduce
$$
 \widetilde\nu_s=P_{x_s}*(\delta_0+e_s\Delta).
$$
For $s\ge j$ this is a probability. Indeed $x_j=H_{j-1}/[z(j-1)]\le1/z<1$, $e_j=1-x_j$, and (3) gives $e_s\ge0$ for $s>j$. A tree of size $j<s<2j$ has at most one target clade, so $e_s\le1$ there. For $s\ge2j$, (3) gives $e_s\le H_j/(4j)<1$. Use $\nu_s=\widetilde\nu_s$ above $j$, and use the exact laws $\delta_0$ below $j$ and $\delta_1$ at $j$. Thus every $\nu_s$ is a probability.

Write $B_s=\tfrac12\|\nu_s-\widetilde\nu_s\|_1$. Below $j$, $e_s=-x_s$, and $\widetilde\nu_s(k)=(1+x_s-k)P_{x_s}(k)$. Its excess above $\delta_0$ is concentrated at $k=1$. At $j$ use the mass at one directly. This gives
$$
 B_s=\begin{cases}
 x_s^2 e^{-x_s},&s<j,\\
 1-e^{-x_j}(1-x_j+x_j^2),&s=j,\\
 0,&s>j.
 \end{cases}
$$
For $s>j$ and $k=s-i$, $\mathbb E_q(e_i+e_k)=e_s$ by the mean recursion, and $x_i+x_k=x_s$. Consequently
$$
 \mathbb E_q(\widetilde\nu_i*\widetilde\nu_k)-\widetilde\nu_s
   =P_{x_s}*\Delta^{*2}\,\mathbb E_q(e_ie_k). \tag{5}
$$
In half the $\ell^1$ norm this costs at most $2|\mathbb E_q(e_i e_k)|$. Expanding each signed child around its probability $\nu_i$ or $\nu_k$ costs at most $B_i+B_k+2B_iB_k$. Convolution with a probability contracts the $\ell^1$ norm. Induction comparing the true split law with $\nu_s$ therefore gives an explicit bound $U_s$ on their total variation,
$$
 U_s=0\ (s\le j),\qquad
 U_s=\mathbb E_q[U_i+U_k+B_i+B_k+2B_iB_k]+2|\mathbb E_q(e_ie_k)|\quad(s>j). \tag{6}
$$
At $n>j$, comparing the Bernoulli factor of mean $e_n$ with $P_{e_n}$ adds at most $e_n(1-e^{-e_n})$. Thus (6) is computable without calculating the full count distribution.

To bound (6) uniformly, expand it as the expected sum of the local errors over split vertices above $j$. Each child is charged at most once for a one-child cost. Since $0\le B_s\le1$, the product of boundary errors is absorbed by their sum. The expectation below $j$ is at most
$\sum_{s<j}\mathbb E N_{n,s}(s\phi_j)^2=O(nH_j^3/j^3)$, by the occupation bound, including the $n$ leaves. At $j$ the cost is $O(m_n x_j)=O(nH_j^2/j^3)$.

For the remaining product in (5) take absolute values inside the split expectation. Put $I=\{j,\ldots,2j-1\}$. By (3), $\sum_{s\in I}|e_s|\lesssim1+H_j\sum_{t<j,\,t\ge1}1/t\lesssim H_j^2$. Outside $I$, $|e_s|\lesssim H_j/j$.

- With both child sizes outside $I$, use $2|e_i e_k|\le e_i^2+e_k^2$. Below $j$ the sum was bounded above. At sizes $s\ge2j$ the expected number of vertices is $O(nH_j/j)$. Their total squared error is $O(nH_j^3/j^3)$.
- With one size in $I$, charge its error times the supremum $O(H_j/j)$ at its sibling. Each $s\in I$ has expected occupation $O(nH_j/j^2)$, so the cost is $O(nH_j^4/j^3)$.
- For $i,k\in I$ the parent has size $s=i+k<4j$. Its expected occupation is $O(nH_j/j^2)$ since $n\ge8j$. The oriented split probability $q_{i+k}(i)$ is $O(1/(jH_j))$. Summing $|e_i e_k|$ over all ordered pairs gives at most $O(H_j^4)$, for a total $O(nH_j^4/j^3)$.

Finally $e_n(1-e^{-e_n})\le e_n^2=O(H_j^2/j^2)$. This proves (4). A Lean lemma checks the finite weighted cancellation used in (5) for rational split weights and residuals. Its proof uses only ring operations, and the real-valued measure identity follows by the displayed convolution argument. [Lean calculation](./DiversityCorrection.lean)

## Summing over all clade sizes

Write $\mathbf p(v)=(e^{-v}v^r/r!)_{r\ge1}$. Its $\ell^1$ mass is $1-e^{-v}$ and $\|\mathbf p(v)-\mathbf p(w)\|_1\le2|v-w|$ by Poisson coupling. We have
$$
 \left\|(\mathbb E K_{n,r})_{r\ge1}
        -\sum_{j\ge2}\mathbf p(n\phi_j)\right\|_1
 = O\big(n^{1/3}(1+L)^{4/3}\big). \tag{7}
$$
Take $J=\lceil n^{1/3}(1+L)^{4/3}\rceil$. The sum below $J$ costs at most $2J$. From $J$ through $n/8$, summing (4) costs $O(n(1+L)^4/J^2)$, and replacing $m_n$ by $n\phi_j$ costs $O(\sum_{j\le n/8}H_j/j)=O((1+L)^2)$ by (3). Above $n/8$, the true expected total mass is at most the expected number of large vertices, $O(1+L)$. The proxy mass is bounded by $n\sum_{j>T}\phi_j=O(1+L)$ for $T=\lfloor n/8\rfloor$, since summation by parts gives
$$
 z\sum_{j>T}\phi_j=H_T/T+\sum_{k>T}k^{-2}.
$$

For the total diversity or a single fixed multiplicity $r$, the right side of (7) improves to $O_r(n^{1/5}(1+L)^2)$. Choose $J=\lceil n^{2/5}(1+L)\rceil$. The earlier variance estimate gives $\operatorname{Var}N_{n,j}\lesssim m_n$ uniformly for $n\ge8j$ (for bounded $j$ use the fixed-size variance bound). For $j\le J$, $m_n\ge n\phi_j$ diverges uniformly. Chebyshev bounds $\Pr(N_{n,j}\le r)$ by $O_r(1/(n\phi_j))$ there, and the same bound holds for a Poisson variable of mean $n\phi_j$. For diversity compare the probabilities of absence. The small-size sum costs $O_r(J^3/(n\log J))$, since $\sum_{j\le J}j^2/H_j=O(J^3/H_J)$ by splitting at $\sqrt J$. The large-size argument for (7) then gives the asserted order. [Uniform variance bound](./growing-counts.md) · [Fixed-size variances](./proof.md)

Independent infinite-urn occupancy theory supplies the analytic setting for $\sum_j\mathbf p(n\phi_j)$. In a single tree the indicators at different vertices depend on ancestral sizes and sibling splits. Equations (4) and (7) control what is lost when its expectations are transferred to the deterministic intensity sum. [Karlin's infinite-urn model](https://doi.org/10.1512/iumj.1968.17.17020) · [Gnedin, Hansen and Pitman on occupancy asymptotics](https://doi.org/10.1214/07-PS092)

## The expansion and its error

Let $b=b_n$ be the large solution to $b^2=nh/z$ with $h=\log b+\gamma$. It exists uniquely with $h>1/2$ for all sufficiently large $n$. For $x\ge2$ put $f(x)=n(\log x+\gamma)/(zx^2)$, which decreases, with $f(b)=1$. We may replace the sum in (7) by $\int_2^\infty\mathbf p(f(x))\,dx$ at the error scale of (7). Indeed $|n\phi_j-f(j)|\lesssim n(1+\log j)/j^3$ by the harmonic-number estimate. Using the first $J$ of (7), the sum below $J$ costs $O(J)$ and the sum above costs $O(n(1+\log J)/J^2)$. For the integral use the same trivial bound below $J$. Above it, the Lipschitz inequality charges at most $2(f(j)-f(j+1))$ per unit interval. These charges telescope. All the polynomial-order errors here are $o(bh^{-k})$ for every fixed $k$.

For explicit vector coefficients change variables to $v=f(x)$, $\ell=\log v$, $t=1/h$, $u=(\log x+\gamma)/h-1$. Then
$$
 u=\tfrac{t}{2}\big[-\ell+\log(1+u)\big],\qquad
 -\frac{dx}{dv}=\frac{b}{2v^{3/2}}A(t,\ell),\qquad
 A(t,\ell)=\frac{\sqrt{1+u}}{1-t/[2(1+u)]}. \tag{8}
$$
Let $A_k(\ell)$ be the Taylor coefficient of $t^k$ at zero with $u(0,\ell)=0$. In particular $A_0=1$, $A_1=1/2-\ell/4$, $A_2=1/4-\ell^2/32$. For every fixed $m\ge0$,
$$
 (\mathbb E K_{n,r})_{r\ge1}
 = b\sum_{k=0}^{m}h^{-k}
 \left(\frac{1}{2r!}\int_0^\infty v^{r-3/2}e^{-v}A_k(\log v)\,dv\right)_{r\ge1}
 +O_{\ell^1,m}(b h^{-m-1}). \tag{9}
$$

Here are details of uniformity over multiplicities. For a fixed sufficiently small $\eta>0$, the map on the right of (8) is a strict contraction of the complex disk $|u|\le1/2$ into itself whenever $|t|(1+|\ell|)\le\eta$. Use the analytic logarithm at one. The fixed point and $A$ are analytic in that $t$-disk by uniform iteration, with a uniform bound on $|A|$. Substitution in (8) gives polynomials $A_k$ of degree at most $k$. Cauchy's estimate and a geometric tail bound the remainder for $|t|(1+|\ell|)\le\eta/2$ by $C_m |t|^{m+1}(1+|\ell|)^{m+1}$. For $e^{-\delta h}\le v\le e^{\delta h}$, with fixed small $\delta$, this branch has $\log x+\gamma>1/2$, hence corresponds to the decreasing branch of $f$. The vector norm of the weight is $(1-e^{-v})v^{-3/2}$, integrable with every fixed power of $|\log v|$.

The large-$v$ tail of the actual integral has mass bounded by $x(e^{\delta h})\le b e^{-\delta h/2}$, using $x=b\sqrt{(1+u)/v}$ and $u\le0$ there. For $v<e^{-\delta h}$, $u\ge0$ and $\log(1+u)\le u$ gives $u\le|\log v|/(2h-1)$. The mass there is bounded by
$C b\int_0^{e^{-\delta h}}v^{-1/2}\sqrt{1+|\log v|/h}\,dv=O_\delta(b e^{-\delta h/2})$.
The polynomial terms in (9) also have exponentially small tails times fixed powers of $h$. This proves (9) in $\ell^1$.

For the diversity there is a shorter coefficient formula. Substitute $x=by$ in $\int_2^\infty(1-e^{-f(x)})\,dx$. Its exponent is $-y^{-2}(1+\log y/h)$. The segment $2/b\le y<e^{-h/2}$ contributes $O(e^{-h/2})$ after division by $b$. On the remaining segment expand in $1/h$. The Taylor remainder is bounded by $C_m h^{-m-1} e^{-1/(2y^2)}(|\log y|/y^2)^{m+1}$, which is integrable. Extending the coefficient integrals down to zero costs an exponentially small error, including the bounded leading integrand. With $v=y^{-2}$ this gives
$$
 \mathbb E D_n=b\left[\sqrt\pi-
 \sum_{k=1}^{m}\frac{\Gamma^{(k)}(k-\tfrac12)}{2^{k+1}k!\,h^k}
 +O_m(h^{-m-1})\right]. \tag{10}
$$
The leading integral follows by parts. The relative $h^{-1}$ coefficient in (10) is $(\gamma+2\log2)/4$. Since $2h=L+\log h-\log z+2\gamma$, iteration gives $2h=L+\log L-\log(2z)+2\gamma+O(\log L/L)$. Expanding $b=\sqrt{nh/z}$ proves (1). For fixed $r$, the relative $h^{-1}$ coefficient in (9) is $1/2-\psi(r-1/2)/4$ with $\psi=\Gamma'/\Gamma$. At $r=1,2$, use $\psi(1/2)=-\gamma-2\log2$ and $\psi(3/2)=\psi(1/2)+2$. Subtracting the diversity coefficient gives relative corrections $1/2$ and zero, which yields (2).

## Finite checks and replay

| Leaves | Tree mean $D_n$ | Leading term | Corrected (1) | Infinite intensity sum | $\mathbb E K_{n,1}/\mathbb E D_n$ |
|---:|---:|---:|---:|---:|---:|
| 32 | 13.5663 | 10.2910 | 14.9975 | 13.7887 | 0.62596 |
| 64 | 20.9387 | 15.9428 | 22.3683 | 21.0838 | 0.60183 |
| 128 | 31.7091 | 24.3530 | 33.1528 | 31.7730 | 0.58514 |
| 256 | 47.4205 | 36.8183 | 48.9026 | 47.3986 | 0.57306 |
| 512 | 70.3048 | 55.2274 | 71.8612 | 70.1931 | 0.56399 |
| 1,024 | 103.5882 | 82.3282 | 105.2704 | 103.3832 | 0.55698 |

At 1,024 leaves the absolute error decreases from 21.2600 sizes to 1.6822 sizes. The infinite-sum approximation changes from a slight overestimate at 128 leaves to a slight underestimate at 256. For target size 46 at 1,024 leaves the actual total variation from a Poisson law of the same mean is 0.0259772. Recursion (6) gives an upper bound of 0.217806 after the final Bernoulli comparison. The full data also cover target sizes 13, 20 and 31. The asymptotic remainder has unspecified constants, so a finite threshold for a chosen accuracy remains open. The written analytic bounds and their occupation input await mathematical review. [Certified intervals](./results/diversity-correction.json) · [Independent check](./results/diversity-correction-verification.json)

From this directory, install the pinned dependencies and use a C++17 compiler with unsigned 128-bit integer arithmetic.

~~~sh
python -m pip install -r requirements.txt
python diversity_correction.py > diversity-correction-replay.json
python verify_diversity_correction.py diversity-correction-replay.json
~~~

The primary code computes exact outward 60-bit dyadic split weights and probability intervals for zero, one and two occurrences. Its infinite sum uses 262,144 sizes and the exact remaining first moment, with a bound for the quadratic tail. FLINT/Arb encloses exponential, Lambert $W$ and gamma derivatives. The verifier uses a separate oriented, per-leaf recursion with outward long-double bounds. Every positive dot contains at most $s$ products. Its margin $8(s+4)$ machine epsilons bounds accumulated relative rounding at $s\le1024$. An absolute allowance of $10^{-200}$ covers underflow accumulated within a dot. Replacing any conditional probability bound above one by one preserves its enclosure. It checks the proxy with a different intensity recurrence and truncation, recomputes the implicit scale by bisection and uses half-integer gamma identities. Binomial-moment inversion recovers all four marginal laws, and ancestor visitation independently sums all local error budgets. [Integer recurrence](./finite_diversity.cpp) · [Primary driver](./diversity_correction.py) · [Independent verifier](./verify_diversity_correction.py)

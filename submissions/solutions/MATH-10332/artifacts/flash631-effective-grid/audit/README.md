# Continuum-to-finite transfer audit

The transfer inequalities hold for real-valued balanced step profiles with values in $[0,1]$. The Fourier rule is exact, the interior restoration preserves both masses, and its overlap error is at most the total leaked mass. The order-$2$ through order-$8$ computations below are certified lower and feasible upper bounds for the discrete relaxation. They do not determine the exact discrete optima.

## Domain and normalization

Use Lebesgue measure on the circle $\mathbb R/4\mathbb Z$. Let $f$ and $g$ vanish off $I=[0,2]$, with $0\le f,g\le1$, $f+g=1$ on $I$, and each integral equal to 1. Set $C_{f,g}(s)=\int f(x)g(x+s)\,dx$. For $|s|\le2$, the circle overlap equals the real-line overlap. Any term that wraps around the circle lands outside $I$, apart from endpoints of measure zero. All circle shifts have a representative in $[-2,2]$, and the real-line overlap vanishes outside that interval.

Let $K\ge0$ be a trigonometric polynomial of degree at most $2n-1$ with $\int K=1$. Sample at $x_j=(j+1/2)/n$ for $0\le j<4n$. Put $a=K*f$, $c=K*g$, and $b=K*1_I$. The grid values satisfy $0\le a_j,c_j\le b_j\le1$ and $a_j+c_j=b_j$. The midpoint rule is exact for trigonometric polynomials of degree less than $4n$. Indeed, the sum of a nonconstant Fourier mode over these evenly spaced points is zero unless its frequency is a multiple of $4n$. Its Lebesgue weight is $1/n$ per point. Applying this rule to $a,c,b$ gives grid sums $n,n,2n$. Applying it to the product $a(x)c(x+k/n)$ is also exact because its degree is at most $4n-2$.

Expanding both convolutions expresses the smoothed overlap as the average

$$
C_{a,c}(s)=\iint K(u)K(v) C_{f,g}(s+u-v)\,du\,dv.
$$

It is at most $\sup_s C_{f,g}(s)$. Thus the sampled array is feasible for the stated discrete problem and its maximum over the grid shifts is at most the original continuum maximum. Taking the infimum over all such $f$ proves $L_n\le\mu$.

## Restoring the ordinary interval

For any feasible discrete array $p$, let $q=b-p$. At the first $2n$ grid points define $d_j=1-b_j$. The total capacity $\sum_{j<2n}d_j$ equals $\sum_{j\ge2n}b_j$, because $\sum_j b_j=2n$. Remove $p,q$ outside the first $2n$ points. Split the interior capacity into additions $\alpha_j+\beta_j=d_j$, with $\alpha_j,\beta_j\ge0$, $\sum\alpha_j=\sum_{j\ge2n}p_j$, and $\sum\beta_j=\sum_{j\ge2n}q_j$. A greedy fill of the capacities supplies $\alpha$, and the leftover capacity is $\beta$. The restored arrays $P,Q$ are complementary on the first $2n$ points, zero elsewhere, and each sums to $n$.

At any cyclic shift, discarding exterior pairs can only lower the old overlap. For the remaining pairs, the increase is

$$
(p_j+\alpha_j)(q_{j+k}+\beta_{j+k})-p_jq_{j+k}
=\alpha_j Q_{j+k}+p_j\beta_{j+k}.
$$

The two factors $Q_{j+k}$ and $p_j$ are at most 1. Summing the increase and dividing by $n$ gives at most $\delta=\sum_{j<2n}d_j/n$ at every shift. For the associated ordinary step functions, the overlap at $s=(k+\theta)/n$ is $(1-\theta)$ times the grid overlap at $k$ plus $\theta$ times the grid overlap at $k+1$, for $0\le\theta\le1$. This follows by cutting each cell at the translated grid boundary. The zero shift is one of the required grid shifts. Consequently the maximum over real shifts equals the maximum over the grid. Together with the inclusion of the ordinary step profiles among the continuum profiles, this gives

$$
L_n\le\mu\le F_n\le L_n+\delta.
$$

Here $F_n$ optimizes over values in $[0,1]$. A binary optimum at fixed order would require a separate rounding argument. If $\mu$ is instead defined as the infimum over measurable indicator partitions, its value agrees with the relaxed infimum. To see this, approximate any relaxed profile in $L^1$ by balanced averages on a fine uniform grid, then round each cell independently with its average as probability. For each nonzero grid shift the expected overlap equals the fractional grid overlap, because the two cells are distinct. Changing one cell changes any overlap by at most twice the cell length. Bounded differences and a union bound control the finitely many grid shifts with error $O(\sqrt{\log m/m})$ on an order-$m$ grid. The same concentration bounds the mass imbalance in cells. Flipping that many cells restores exact balance with the same order of overlap error, and the binary zero-lag overlap is zero. Interpolation then controls all real shifts. This is an asymptotic argument and does not supply a fixed-order binary error of $\delta$.

## Leakage of the squared Fejér kernel

For a displacement $u\in[-2,2]$, exactly $\lfloor n|u|+1/2\rfloor$ of the $2n$ interior midpoints leave the interval, except at half-step ties. At those displacements the count depends on the boundary convention. They have zero mass under $K(u)\,du$. Integrating the count proves the stated expectation formula for $\delta$.

For the Jackson choice in this audit, square the Fejér polynomial with coefficients $n-|k|$ for $|k|<n$. Its unnormalized square has constant coefficient $A_n=\sum_{|k|<n}(n-|k|)^2=n(2n^2+1)/3$. The resulting probability density is

$$
K_n(u)=\frac1{4A_n}\left(\frac{\sin(n\pi u/4)}{\sin(\pi u/4)}\right)^4.
$$

It has degree $2n-2$. For $t=nu$, the scaled density $K_n(t/n)/n$ converges to $\frac38(\sin(\pi t/4)/(\pi t/4))^4$. Throughout its support it is bounded by $\min(3/8,6/|t|^4)$. The first bound uses the length-$n$ exponential sum, and the second uses $\sin(\pi|t|/(4n))\ge |t|/(2n)$ for $|t|\le2n$. The same bound times $|t|+1/2$ is integrable, giving convergence of the rounded first moments. The limit constant obeys

$$
0.81070 < \lim_{n\to\infty} n\delta_n < 0.81074.
$$

The ball-arithmetic check integrates over the first 240 rounded bins and bounds the rest by $(3/4)(4/\pi)^4(1/(2T^2)+1/(6T^3))$, where $T=240.5$. The constant is asymptotic. For example, the finite values are $2\delta_2\simeq0.890955$ and $8\delta_8\simeq0.823047$. The ball-arithmetic program also recomputes each finite leakage by integrating the kernel over the displacement bins. [Kernel check](kernel_controls.py) · [Interval results](kernel-controls.json)

## A uniform error bound from the sine window

Write an even probability kernel of degree at most $2n-1$ as $K(u)=\tfrac14[1+2\sum_{k=1}^{2n-1}c_k\cos(k\pi u/2)]$. Integrating the ordinary distance gives

$$
\mathbb E|u|=1-\frac8{\pi^2}\sum_{k\text{ odd}}\frac{c_k}{k^2}.
$$

For the midpoint leakage, direct integration of the rounded displacement bins, or summation of the $2n$ interior midpoint samples, gives

$$
\delta=1-\frac2{n\pi}\sum_{k\text{ odd}}\frac{c_k}{k\sin(k\pi/(4n))}.
$$

Each $k\pi/(4n)$ lies in $(0,\pi/2)$, and $\sin x\le x$. Therefore $\delta\le\mathbb E|u|$ when all the $c_k$ are nonnegative.

Take $v_j=\sin((j+1)\pi/(2n+1))$ for $j=0,\ldots,2n-1$ and $K(u)=|\sum_j v_j e^{ij\pi u/2}|^2/(4\sum_jv_j^2)$. The Fourier coefficients are nonnegative because the $v_j$ are positive. The recurrence $v_{j-1}+v_{j+1}=2\cos(\pi/(2n+1))v_j$, with zeros just beyond the endpoints, gives $c_1=\cos(\pi/(2n+1))$. With $s=\sin(\pi |u|/4)$ this implies $\mathbb E s^2=\sin^2(\pi/(4n+2))$. The arcsine series has positive coefficients, so $\arcsin s\le s+(\pi/2-1)s^2$ on $[0,1]$. Cauchy–Schwarz and $\sin x\le x$ now give the explicit bound

$$
\delta\le \frac2{2n+1}+\frac{\pi(\pi/2-1)}{(2n+1)^2}<\frac1n.
$$

The strict inequality follows from $\pi(\pi/2-1)<2$, which follows already from $\pi<22/7$. The resulting transfer error below $1/n$ holds at every positive integer order for this kernel.

The least possible leakage within the nonnegative degree-$2n-1$ kernel class is also a finite matrix problem. By Fejér–Riesz factorization, every such kernel is a normalized square of a polynomial of degree at most $2n-1$. For a nonnegative trigonometric polynomial, reciprocal-conjugate roots off the unit circle pair up, and roots on the circle have even multiplicity. Choosing one root from each off-circle pair and half of each on-circle multiplicity gives the square factor. The leakage is the Rayleigh quotient of the rounded-distance Toeplitz matrix. Its diagonal is 1, its even off-diagonals vanish, and offset $k$ odd gives $-1/[n\pi k\sin(k\pi/(4n))]$.

The independent sine-window test integrates the displacement bins and compares every Toeplitz coefficient for orders 1 through 8, 16, and 34. It also checks all ten saved optimal-kernel intervals through order 256, each with width $10^{-12}$. For the largest eigenvalue of the nonnegative matrix obtained by subtracting the leakage matrix from the identity, it uses all row sums after a positive diagonal similarity as an upper bound and a Rayleigh quotient as a lower bound. [Sine and Toeplitz checker](sine_controls.py) · [Independent interval output](sine-controls.json) · [Saved eigenvalue inputs](../kernel/kernel_vectors.json)

## Exact lower certificates for the sampled problems

Let $z_j=2p_j-b_j$ so $|z_j|\le b_j$ and $\sum z_j=0$. For nonnegative symmetric lag weights $w_k=w_{-k}$ summing to 1, let $W_{ij}=w_{j-i}$ with indices modulo $4n$. The weighted overlap is

$$
\sum_k w_k C_k(p)=\frac{b^\top Wb-z^\top Wz}{4n}.
$$

Symmetric lag weights cancel the two linear cross terms. If $y_j\ge0$, $\eta_S\ge0$, and $\operatorname{diag}(y)+\sum_S\eta_S 1_S1_S^\top-W$ is positive semidefinite on the zero-sum subspace, then

$$
L_n\ge\frac{b^\top Wb-\sum_j y_jb_j^2-\sum_S\eta_S\min(\sum_{j\in S}b_j,\sum_{j\notin S}b_j)^2}{4n}.
$$

The last term uses $\sum z_j=0$ as well as the individual box bounds. The SDP proposes symmetric lag weights and nonnegative multipliers. The verifier uses rational weights, integer Sylvester tests on the zero-sum subspace, and outward rational enclosures for each $b_j$. It reconstructs the kernel Fourier coefficients by squaring the Fejér polynomial and uses alternating series for Machin's formula for $\pi$ and for sine. It uses the lower box endpoints in the positive weighted correlations and the upper endpoints in the subtracted terms. The simpler certificate takes all $\eta_S=0$. The sample aggregation over centered intervals and edge strips changed the certified values by less than $10^{-9}$.

| $n$ | Certified global lower bound | Verified feasible upper bound | $\delta_n$ (rounded) |
| ---: | ---: | ---: | ---: |
| 2 | 0.250952 | 0.278376 | 0.445477 |
| 3 | 0.271725 | 0.329380 | 0.288495 |
| 4 | 0.286253 | 0.348777 | 0.211477 |
| 5 | 0.293910 | 0.359725 | 0.167340 |
| 6 | 0.298542 | 0.365793 | 0.138346 |
| 7 | 0.301386 | 0.369776 | 0.118012 |
| 8 | 0.303541 | 0.372282 | 0.102881 |

These brackets use the squared Fejér kernel. The lower and upper columns are rounded outward. Exact fractions are in the run output. The upper column comes from local numerical proposals followed by exact feasibility, mass and overlap checks. An upper candidate bounds the global infimum from above by feasibility. The optimizer's status is immaterial to that statement. [Exact coefficient data](certificates.json) · [Verified brackets](verified-bounds.jsonl)

## Reproduction

The bracket checker needs only the Python standard library. Generating numerical proposals uses NumPy, SciPy and CVXOPT. The independent leakage calculation uses `python-flint` 0.9.0. The scripts run serially. From this directory use the following commands.

```powershell
python -B transfer_bounds.py
python -B controls.py
python -B kernel_controls.py
python -B sine_controls.py
```

The controls passed 42 mass restorations, 1,288 literal real-shift interpolation checks, 282 circular crossing counts and 24 trigonometric product quadratures. The degree-$2n$ quadrature stress case aliases at every tested order. Both deliberately corrupted certificates were rejected. [Control output](controls.json) · [Source and output hashes](receipt.json)

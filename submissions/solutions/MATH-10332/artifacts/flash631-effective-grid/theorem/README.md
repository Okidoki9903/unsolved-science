# An effective finite approximation to the Erdős minimum-overlap constant

Let $M(n)$ be the least possible largest multiplicity of a signed difference between a one and a zero in a binary word with $n$ of each letter. Write $\mu=\lim M(n)/n$. For $n\ge1$, let $F_n$ be the least peak overlap among **fractional** words on $2n$ equal cells of $[0,2]$. The cells have width $1/n$. The result below gives an explicit finite lower optimization $L_n$ with

$$L_n(K)\ \le\ \mu\ \le\ F_n\ \le\ L_n(K)+\delta_n(K).$$

The sine window below gives **$\delta_n(K)<1/n$ for every $n$**. A second window, the squared Fejér kernel, gives explicit interval certificates in the last table.

A finite optimization over rational heights also suffices. If $F_{n,q}$ is the minimum using only heights in $\{0,1/q,\ldots,1\}$, then

$$ F_{n,q}-1/n-1/q\ <\ \mu\ \le\ F_{n,q}\qquad(n,q\ge1). $$

Thus *global* optimization of rational step profiles converges with a stated error, without a smoothness assumption on any minimizing density. A single feasible profile still supplies only its upper bound. Both results concern approximation of the constant. The numerical certificates below evaluate the approximation error.

## The continuum and step objectives

Let $f:[0,2)\to[0,1]$ have Lebesgue integral one. Extend both $f$ and $g=1-f$ by zero outside $[0,2)$. Define the peak $P(f)=\sup_{s\in\mathbb R}\int_{\mathbb R} f(x)g(x+s)\,dx$. The theorem of Swinnerton-Dyer recorded by Haugland identifies $\mu$ with the infimum of $P(f)$ over admissible step functions. Starting the proof with these functions suffices. Replacing $s$ by $-s$ changes the convention for the sign of a difference and preserves the peak. [Haugland, *Advances in the Minimum Overlap Problem* (1996)](https://www.sciencedirect.com/science/article/pii/S0022314X96900645) · [Haugland, *The minimum overlap problem revisited*, first page](https://arxiv.org/pdf/1609.08000)

For heights $a_0,\dots,a_{2n-1}\in[0,1]$ with $\sum a_i=n$, define

$$H_a(k)=\frac1n\sum_{\substack{0\le i<2n\\0\le i+k<2n}} a_i(1-a_{i+k}),\qquad F_n=\min_a\max_{k\in\mathbb Z}H_a(k).$$

Include the shift $k=0$. Fractional colors can overlap at that shift. For $s=(k+v)/n$, $0\le v\le1$, the continuum overlap of the associated step function is $(1-v)H_a(k)+vH_a(k+1)$. Cutting a cell at the translated grid boundary gives the two lengths $(1-v)/n$ and $v/n$, including for negative shifts. The largest value occurs at a grid shift. Thus $\mu\le F_n$. The minimum exists by compactness and continuity.

## A finite lower optimization

Use the circle $\mathbb R/(4\mathbb Z)$ in physical coordinates $x$. Write both zero-extended functions on one period $[0,4)$, supported on $I=[0,2)$. For $s\in[-2,2]$ their circular correlation (integrated with $dx$) agrees with the original one. Periodic copies of the support can meet only on endpoints when $|s|=2$. Hence the original peak bounds every circular correlation.

Use a nonnegative trigonometric polynomial $K$ in the unit-period coordinate $t$, of degree $d\le 2n-1$ with $\int_{-1/2}^{1/2}K(t)\,dt=1$. Define

$$Tf(x)=\int_{-1/2}^{1/2}K(t)f(x-4t)\,dt.$$

Here $dt$ is probability measure on the unit circle. Equivalently one integrates $K(u/4)f(x-u)\,du/4$ over $-2\le u\le2$. Masses and overlap integrals in physical coordinates always use $dx$. The smoothed functions $Tf,Tg$ are nonnegative, have Lebesgue integral one each, and sum to $T1_I\le1$. Their overlap at any shift is an average of the original circular overlaps at shifts $s+4t-4t'$ with weights $K(t)K(t')$. It is at most $P(f)$.

Take the $4n$ midpoints $x_j=(j+1/2)/n$, $0\le j<4n$. Write $b_j=T1_I(x_j)$. The physical quadrature rule

$$\int_0^4 A(x)\,dx=\frac1n\sum_{j=0}^{4n-1}A(x_j)$$

is exact for each trigonometric polynomial in $x/4$ of degree strictly less than $4n$. Each nonconstant Fourier mode in that range sums to zero, and both sides give four on the constant one. This applies to each smoothed function and to every product $Tf(x)\,Tg(x+k/n)$ since $2d<4n$.

Take all subscripts modulo $4n$ in

$$
L_n(K)=\min_{\substack{0\le p_j\le b_j\\ \sum_j p_j=n}}\
\max_{0\le k<4n}\frac1n\sum_{j=0}^{4n-1} p_j(b_{j+k}-p_{j+k}).
$$

The feasible set is compact and nonempty since $\sum_j b_j=2n$. For every admissible $f$, $p_j=Tf(x_j)$ is feasible and $b_j-p_j=Tg(x_j)$. Exact quadrature proves that every shift in this finite objective is bounded by $P(f)$. Taking infima gives $L_n(K)\le\mu$. One may restrict feasible $p$ to sampled trigonometric polynomials of degree at most $d$, because the proof provides such a $p$ for every $f$.

### Returning to a balanced step word

For a minimizer $p$, set $r=b-p$. Both $p$ and $r$ have sum $n$. Retain the samples $0\le j<2n$ and put $h_j=1-b_j$ there. The deficits in the retained totals are $A=n-\sum_{j<2n}p_j\ge0$ and $B=n-\sum_{j<2n}r_j\ge0$. They satisfy $A+B=\sum_{j<2n}h_j$. If $A+B>0$, add $A h_j/(A+B)$ to $p_j$ and $B h_j/(A+B)$ to $r_j$. If $A+B=0$ no additions are needed. The completed pair consists of complementary colors in $[0,1]$ with the prescribed masses.

For each ordinary signed shift, discarding exterior entries can only lower its corresponding circular sum because all products are nonnegative. Write $\alpha_i,\beta_j$ for the additions to $p_i,r_j$. At an included pair,

$$ (p_i+\alpha_i)(r_j+\beta_j)-p_i r_j=\alpha_i(r_j+\beta_j)+p_i\beta_j\le\alpha_i+\beta_j. $$

At fixed shift each index occurs at most once in each role. Hence the normalized increase is at most

$$\delta_n(K)=\frac1n\sum_{j<2n}(1-b_j).$$

This proves $F_n\le L_n(K)+\delta_n(K)$. The argument applies to the band-restricted minimum as well.

## Exact boundary loss and a uniform estimate

At a fixed displacement $u=4t\in[-2,2]$, the number of interior midpoints outside $I+u$ is $\lfloor n|u|+1/2\rfloor$, except at midpoint ties. There are finitely many ties, with zero $K(t)\,dt$ mass. Integrating gives the exact **amount of missing mass** used in the proof,

$$\delta_n(K)=\int_{-1/2}^{1/2}K(t)\frac{\lfloor4n|t|+1/2\rfloor}{n}\,dt.$$

This equality determines the correction exactly for a chosen kernel. The actual increase of a particular shift after completion can be smaller.

For a concrete choice set $J_n(t)=n^{-1}|\sum_{v=0}^{n-1}e^{2\pi i v t}|^2$, the Fejér kernel. Take $K=J_n^2/Z$ with $Z=\int J_n^2=(2n^2+1)/(3n)$, and write $L_n=L_n(K)$, $\delta_n=\delta_n(K)$. Indeed the Fourier coefficients of $J_n$ are $a_i/n$ where $a_i=\max(n-|i|,0)$, and $Z=\sum_i a_i^2/n^2$. The normalized coefficient of $K$ at frequency $j$ is

$$k_j=\frac{\sum_{i\in\mathbb Z}a_i a_{i+j}}{\sum_{i\in\mathbb Z}a_i^2}.$$

The degree is $2n-2$. The staircase $H(t)=\lfloor4n|t|+1/2\rfloor/n$ is almost everywhere the sum of the $2n$ indicators $n^{-1}1_{\{|t|\ge (r-1/2)/(4n)\}}$, $1\le r\le2n$. Its mean is one. At frequency $1\le j<4n$ its coefficient is

$$
-\frac{1}{\pi n j}\sum_{r=1}^{2n}\sin\!\left(\frac{2\pi j(r-1/2)}{4n}\right)
=-\frac{\sin^2(\pi j/2)}{\pi n j\sin(\pi j/(4n))}.
$$

The last equality follows by summing a geometric progression. Integrating $K H$ uses only finitely many coefficients and gives

$$\boxed{\displaystyle \delta_n=1-2\!\!\sum_{\substack{1\le j\le2n-2\\j\ {\rm odd}}}
\frac{k_j}{\pi n j\sin(\pi j/(4n))}.}$$

For $0<|t|\le1/2$, $\sin(\pi|t|)\ge2|t|$ gives $J_n(t)\le\min(n,1/(4nt^2))$. Also $H(t)\le4|t|+1/(2n)$. Splitting the first-moment integral at $1/(2n)$ yields

$$\int_{-1/2}^{1/2}4|t|K(t)\,dt
\le\frac8Z\left(\int_0^{1/(2n)}tn^2\,dt+\int_{1/(2n)}^{1/2}\frac{dt}{16n^2t^3}\right)
\le\frac2Z\le\frac3n.$$

Consequently $\delta_n\le7/(2n)$. For $n=1$, $K=1$, $b_j=1/2$ and $\delta_1=1$, in agreement with the empty Fourier sum.

### A sine window with error below $1/n$

Let $m=2n+1$, $\theta=\pi/m$ and $v_i=\sin((i+1)\theta)$ for $0\le i\le2n-1$. Take the degree-$(2n-1)$ polynomial

$$K_{\rm s}(t)=\frac{\left|\sum_{\ell=0}^{2n-1}v_\ell e^{2\pi\mathrm{i}\ell t}\right|^2}{\sum_\ell v_\ell^2}.$$

All its Fourier coefficients are nonnegative because all $v_i>0$. The function $4|t|$ on $[-1/2,1/2]$ has mean one, vanishing nonzero even coefficients and odd coefficients $-4/(\pi^2j^2)$, by integration by parts. The staircase $H$ has the same mean and, for every positive odd $j\le2n-1$, its coefficient is at most $-4/(\pi^2j^2)$ since $\sin(\pi j/(4n))\le\pi j/(4n)$. Therefore $\delta_n(K_{\rm s})\le\mathbb E_{K_{\rm s}}[4|t|]$.

Put $s=\sin(\pi|t|)$. The first coefficient of $K_{\rm s}$ equals $\cos\theta$. Indeed, set $v_{-1}=v_{2n}=0$, multiply $v_{i-1}+v_{i+1}=2\cos(\theta)v_i$ by $v_i$ and sum. Thus $\mathbb E s^2=(1-\cos\theta)/2=\sin^2(\theta/2)$. The positive power series for $\arcsin$ gives $\arcsin(s)\le s+(\pi/2-1)s^2$ on $[0,1]$, using the sum of its coefficients from cubic order onward at $s=1$. Cauchy–Schwarz and $\sin(\theta/2)\le\theta/2$ give

$$\delta_n(K_{\rm s})\le\frac4\pi\mathbb E[\arcsin(s)]\le\frac{2}{m}+\frac{\pi(\pi/2-1)}{m^2}<\frac1n.$$

For the last inequality, $\pi(\pi/2-1)<2$ follows for example from $\pi<22/7$, and $2/m+2/m^2<2/(m-1)=1/n$. The same construction and estimate apply at $n=1$. [Sine window and additional kernel certificates](../kernel/README.md)

## A finite rational search with a certified accuracy

For a fixed shift the unnormalized function $nH_a(k)$ is 1-Lipschitz in each individual height. For $k\ne0$ its derivative in $a_i$ is the outgoing factor $1-a_{i+k}$ minus the incoming factor $a_{i-k}$, omitting an out-of-range term. For $k=0$ it is $1-2a_i$. Thus

$$|\max_k H_a(k)-\max_k H_z(k)|\le n^{-1}\sum_i|a_i-z_i|.$$

Fix an integer denominator $q\ge1$. For an optimizer $a$ of $F_n$, write each $q a_i$ as an integer plus $r_i\in[0,1)$. The sum $R=\sum_i r_i$ is an integer. Round the $R$ largest remainders up and all others down, preserving the exact prescribed total. If $R>0$ at least $R$ remainders are positive, so an entry at its upper endpoint is never rounded up. The sum of the $2n-R$ unselected remainders is at most $R(2n-R)/(2n)$ by comparison with their overall mean. The total absolute rounding error in the heights is twice this sum divided by $q$, hence at most $n/q$. This also covers $R=0$.

The rounded profile has peak at most $F_n+1/q$. Using any allowed kernel and then the sine window gives

$$\mu\le F_{n,q}\le\mu+\delta_n(K_{\rm s})+1/q<\mu+1/n+1/q.$$

All objective values in this last minimization are integer multiples of $1/(nq^2)$. For example choosing $n=q\ge 2/\varepsilon$ makes the enclosure width at most $\varepsilon$. This is a convergence guarantee. The number of possible height vectors can make exact enumeration impractical.

## An elementary reverse estimate for ordinary binary words

Choose independent bits $X_i$ with means $a_i$ from an optimizer of $F_n$. At a nonzero shift the expected directed count is exactly $nH_a(k)$ by independence. The binary count at zero is identically zero. Flipping a bit changes any one directed count at nonzero shift by at most one, by the same outgoing-minus-incoming formula. Write $S=\sum_iX_i$, so $\mathbb E S=n$.

The bounded-differences inequality gives probability at most $\exp(-t^2/n)$ that a specified directed count exceeds its mean by $t$, and probability at most $2\exp(-v^2/n)$ that $|S-n|>v$. There are $4n-2$ nonzero shifts in range. With $t=\sqrt{n\log(8n)}$ and $v=\sqrt{n\log4}$, the sum of these failure probabilities is at most $(4n-2)/(8n)+1/2<1$. Some realization therefore satisfies all the bounds. Flip $|S-n|$ bits of the more numerous color to balance it. Every count increases by at most $|S-n|$. This proves

$$
\mu\le\frac{M(n)}n<\mu+\frac1n+\sqrt{\frac{\log(8n)}n}+\sqrt{\frac{\log4}n}.
$$

For the first inequality the binary profile itself is an admissible step function. The logarithms are natural. Using the exact lag distribution sharpens the leading coefficient from 1 to below $0.687$ and supports deterministic rounding for rational heights. [Sharper binary bound and algorithms](../binary-rate/README.md) · [McDiarmid, *On the method of bounded differences*](https://www.cambridge.org/core/books/abs/surveys-in-combinatorics-1989/on-the-method-of-bounded-differences/AABA597B562BDA7D89C6077E302694FB)

## Numerical checks and related work

One can compute a simple lower bound on $L_n(K)$ directly from the smoothed window $b$. For a feasible $p$, put $r=b-p$ and $C_k=n^{-1}\sum_jp_j r_{j+k}$. Then $\sum_k C_k=n$ since $\sum p_j=\sum r_j=n$. At each circular shift,

$$C_k+C_{-k}\ \le\ U_k,\qquad U_k=\frac1n\sum_j b_j b_{j+k},$$

because $p_j r_{j+k}+r_j p_{j+k}\le b_j b_{j+k}$. If every $C_k\le z$, this requires $2n\le\sum_{k=0}^{4n-1}\min(2z,U_k)$. A strict inequality in the opposite direction therefore certifies $L_n(K)>z$ and $\mu>z$. For the squared Fejér window the verifier obtains $\mu>0.29250$ at order 34 and $\mu>0.29288$ at order 256. These weak lower bounds give small examples that exercise the transfer all the way to the continuum. White's published lower bound is much stronger. [White, Theorem 1](https://arxiv.org/html/2201.05704v1)

From this directory run **python -B verify_transfer.py** with python-flint 0.9.0. Optional positive integers select other orders. The first calculation evaluates the exact Fourier sum with 120-bit Arb real balls. The second obtains the coefficients by a separate integer convolution and sums the vacancies of the actual midpoint samples of $T1_I$. For this second calculation the Fourier coefficients of $1_I$ in the unit-period coordinate are $1/2$ at zero, $1/(\pi i j)$ at odd $j$, and zero otherwise. The checker compares the two enclosures and verifies the following strict rational upper bounds. Its default run also checks $n=1,2,3$.

| $n$ | Number of cells | Upper bound for $\delta_n$ |
|---:|---:|---:|
| 34 | 68 | 0.023876100 |
| 42 | 84 | 0.019320367 |
| 63 | 126 | 0.012874238 |
| 128 | 256 | 0.006334518 |
| 256 | 512 | 0.003166979 |
| 512 | 1024 | 0.001583450 |

Zanghi discusses the same reverse-bound question in §8. He derives a detail-energy obstruction for projecting the original density directly to cell averages. Here the averaged objects are the two colors on a padded circle, and exact quadrature applies to their smoothed product. Samar’s pinned lower certificate instead uses random offsets, a Bessel inequality and semidefinite constraints for cell values. The argument here uses neither source's numerical coefficients. A priority judgment would require further literature review, including the full 1996 paper. [Zanghi’s technical note](https://www.benzanghi.com/blog/erdos-minimum-overlap-technical) · [Samar’s certificate and method](https://github.com/jsamar/erdos-min-overlap-record/tree/3930d3ab82189a9cb525a9bc300035c54a43a069/c1b_lower_n500_v3) · [Verifier source](verify_transfer.py)

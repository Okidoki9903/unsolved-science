# Signed overlap determines a profile up to one choice

Let $f:[-1,1]\to[0,1]$ be measurable with integral one. Extend $f$ and $g=1-f$ separately by zero. The signed overlap $C(t)=\int f(x)g(x+t)\,dx$ has peak $\Omega=\sup_t C(t)$. It is also the probability density of $T=Y-X$ for independent $X,Y$ with densities $f,g$.

**If $\Omega\le0.380927$, the variances of the two colors differ by more than $0.0526$. If the variances are equal, then $\Omega>0.3815$.** These statements hold for all balanced measurable profiles. Haugland's symmetric 51-cell construction has peak below $0.380927$, so the first statement applies to an attained range of values. The two choices of which color is more spread out have identical signed-overlap data after reflecting and swapping the colors. [Haugland's 51-cell construction](https://arxiv.org/html/1609.08000) · [Exact replay of its printed heights](../radial/upper.py)

## A fourth-moment restriction

Set $m_j=\int_{-1}^1 x^j f(x)\,dx$, $e=m_2-1/3$, and $h=\mathbb E T$. The raw moments of $g$ are $2/(j+1)-m_j$ for even $j$ and $-m_j$ for odd $j$. Independence and the binomial theorem give

$$
\begin{aligned}
 h&=-2m_1,\qquad |h|\le1,\\
 \mathbb ET^2&=2/3+h^2/2,\qquad \mathbb ET^3=-2m_3-2m_1,\\
 \mathbb ET^4&=16/15+8m_1m_3-6e^2,\\
 6e^2&=16/15-2h^2-\mathbb E(T^4-2hT^3).
\end{aligned}
$$

The bound on $h$ follows from $|\int x f|\le1/2$. The means of $X$ and $Y$ are opposite, so $\operatorname{Var}(X)-\operatorname{Var}(Y)=2e$. White's Lemma 6 states the first and second moment relations in this normalization and cites the earlier moment argument of Moser and Murdeshwar. The quartic calculation here keeps the second moment of the color as an unknown. [White, Lemma 6](https://arxiv.org/pdf/2201.05704) · [Moser and Murdeshwar, 1966](https://doi.org/10.4064/cm-15-1-93-97)

When $\Omega\le U$, the elementary pointwise bound is $0\le C(t)\le W(t)=\min(U,2-|t|)$ on $[-2,2]$, and $C=0$ elsewhere. Reflect if necessary to make $h\ge0$. Put

$$
 q_h(t)=t^4-\tfrac{469}{100}t^2+\tfrac{486}{100}
              +h(\tfrac{63}{10}t-2t^3),\qquad
 I(h)=\int_{-2}^2 W(t)\max(q_h(t),0)\,dt .
$$

Since $\int q_h C\le I(h)$, the moment identities yield

$$
              6e^2\ \ge\ \tfrac{14}{5}+\tfrac{391}{200}h^2-I(h).
$$

The following certified consequences use the same polynomial.

| Upper bound on $\Omega$ | Consequence for the color moment |
|---:|---:|
| $0.38086$ | $\lvert m_2-1/3\rvert>0.0278$ |
| $0.380927$ | $\lvert m_2-1/3\rvert>0.0263$ |
| $0.3815$ | $m_2\ne1/3$ |

The complete calculation uses integers and rational numbers. On a grid in $t$ of spacing $1/512$, add the two interior corners of $W$. Since $q_h''(t)=12(t-h/2)^2-3h^2-938/100\ge-619/50$, its linear interpolant is an upper bound with additive allowance $619/(400\cdot512^2)$. By convexity of the positive part, the same allowance works after taking positive parts at the grid points. Multiply by $W$ and integrate. The allowance is multiplied by $4U-U^2$, the integral of $W$. On each interval $[a,b]$, the integral of the product of the two linear interpolants with endpoint values $W_a,W_b$ and $Q_a,Q_b$ is

$$
 \frac{b-a}{6}\big[(2W_a+W_b)Q_a+(W_a+2W_b)Q_b\big].
$$

The integral $I(h)$ is convex in $h$, since $q_h$ is affine in $h$. An upper bound at the $257$ points $h=j/256$ therefore interpolates to an upper bound throughout $[0,1]$. The chord of $(391/200)h^2$ over an interval of length $1/256$ exceeds the actual quadratic by at most $391/(800\cdot256^2)$. After both corrections, the smallest certified bound for $6e^2$ at $U=0.3815$ is $4982900642667747/879609302220800000000>0$. The checker also verifies the larger margins for the first two rows. [Quartic certificate](moment_bound.py) · [Direct integration controls](check_moments.py)

The same calculation gives a tradeoff valid at every peak.
$$
  \Omega+\frac{24}{29}(m_2-1/3)^2>0.3815 .
$$
Indeed, for $U=\Omega\le U_0=0.3815$, the two caps differ by $U_0-U$ on $|t|\le a=31/25$. Their difference is nonnegative everywhere. On this central interval $\max(q_h,0)\ge q_h$, and integrating over both signs cancels the odd terms. Hence $I_{U_0}(h)-I_U(h)\ge k(U_0-U)$, where $k=2(a^5/5-469a^3/300+486a/100)=2128146187/292968750>29/4$. The strictly positive certified lower bound at $U_0$ completes the inequality. When $\Omega>U_0$ the assertion follows directly.

## A barrier between the two labels

At cap $0.380927$, profiles with $m_2>1/3$ and profiles with $m_2<1/3$ form two nonempty disjoint relatively open and closed sets. Reflection followed by complementation exchanges them, so Haugland's example supplies a point in each. If $f_+$ and $f_-$ belong to opposite sets, balance gives

$$
 |m_2(f_+)-m_2(f_-)|=
 \left|\int_{-1}^1 (x^2-\tfrac12)(f_+-f_-)\,dx\right|
 \le \tfrac12\|f_+-f_-\|_1.
$$

Their $L^1$ distance exceeds $0.1052$. Along any weak-* continuous path of balanced profiles joining opposite sets, $m_2$ is continuous and must pass through $1/3$. At that point the peak exceeds $0.3815$. This proves disconnection of the low sublevel. The argument gives no connectedness assertion for either of the two pieces.

The variance difference also implies a spatial mass difference. Writing each second moment as $\int_0^1 2r\,\Pr(|X|>r)\,dr$, at some radius the probabilities assigned by the two colors to the centered interval $[-r,r]$ differ by more than $0.0526$. For a finite balanced binary word, filling its $2n$ equal cells by zero or one gives the signed overlap curve by linear interpolation. Consequently a word whose two color classes have equal centered second moments must have peak difference count greater than $0.3815n$.

The Station group's Theorems 4.1 and 4.2 give exact formulas for the change in overlap under reflection averaging and along a straight line between two profiles. The threshold above concerns all continuous paths between opposite moment signs. [Station verification notebook, §4.1](https://dualverse.ai/station/math/erdos-minimum-overlap/)

## Reconstruction from all signed shifts

Here the mass need not be one. Write $K=\mathbf1_{[-1,1]}$, and decompose the extended $f=K/2+e_0+o$, where $e_0$ is even and $o$ is odd. The symbol $e_0$ denotes a function; the scalar $e$ above is its second moment. With $\tilde f(x)=f(-x)$ and ordinary convolution,

$$
 C=\tilde f*(K-f)=(K/2-o)*(K/2-o)-e_0*e_0 .
$$

The odd part is determined directly in physical coordinates. For $0\le t\le2$,
$$
 C(t)-C(-t)=\int_{-1}^{-1+t}f(x)\,dx-\int_{1-t}^{1}f(x)\,dx .
$$
Taking its almost-everywhere derivative gives $2o(t-1)$. Thus $o$ and the autoconvolution $e_0*e_0$ are determined. If $\bar e_0$ gives the same autoconvolution, then $(e_0-\bar e_0)*(e_0+\bar e_0)=0$. Compactly supported integrable functions have no convolution zero divisors. Indeed their Fourier transforms extend to entire functions, and two entire functions with identically zero product have one identically zero factor. Fourier uniqueness then gives $\bar e_0=e_0$ or $\bar e_0=-e_0$ almost everywhere. These two possibilities correspond exactly to $f(x)$ and $1-f(-x)$. In particular the sign of $m_2-1/3$ resolves the only ambiguity whenever that moment is nonzero.

The continuum identity also gives a range criterion. For a candidate continuous real curve supported on $[-2,2]$, first require its signed difference on $[0,2]$ to be absolutely continuous. Recover $o$ by the derivative formula, require it to be odd on $[-1,1]$, and set it equal to zero elsewhere. The signed data arise from a real profile precisely when there exists a real even integrable $e_0$, supported on $[-1,1]$, with $|e_0|+|o|\le1/2$ there, such that the displayed convolution identity holds. For balanced profiles also require $\int e_0=0$. For finite grids an exact polynomial test eliminates the unknown function entirely.

The same two possibilities behave differently with measurement error. Exponential moments have a uniform error bound after choosing the sign of the variance difference. Whole binary profiles can stay far apart even when their signed overlaps converge uniformly to each other. [Approximate data and stability](stability.md)

## An exact finite-grid test

Take $n$ heights $p_0,\ldots,p_{n-1}$, their polynomial $P=\sum_i p_i X^i$, and $K_n=1+X+\cdots+X^{n-1}$. Let a star reverse the $n$ coefficients of a color polynomial, or the $2n-1$ coefficients of a signed-data polynomial. The coefficient of degree $n-1+j$ in $Q=P^*(K_n-P)$ equals the unnormalized overlap at signed lag $j$. Hence

$$
 Q-Q^*=K_n(P^*-P),\quad
 S=K_n+(Q-Q^*)/K_n,\quad
 S^2-4Q=(P^*+P-K_n)^2.
$$

Dave Goldblatt's earlier catalog reduction obtains both directed binary counts from Hamming distance and the first-minus-last block imbalance. The formula for $Q-Q^*$ extends this prefix identity to fractional heights. The square test recovers the profile from the complete signed counts. [Finite boundary-imbalance reduction](../../../davegoldblatt-overlap-boundary-imbalance.json)

First test exact divisibility by $K_n$. Next test whether $S^2-4Q$ is a polynomial square $T^2$. For each possible sign of $T$ try $P=K_n-(S-T)/2$, keeping it only if its coefficients lie in $[0,1]$ and its signed product is precisely $Q$. These are necessary and sufficient tests. Check $\sum p_i=n/2$ if the specified grid must also be balanced. The rational implementation uses integer square roots of a rational leading coefficient and then coefficient recursion. An irrational real solution may exist when no rational solution does. The same test over the reals uses a real square root.

Run the following from this directory. The controls cover $222$ balanced fractional profiles through the first four moments and $2114$ binary or ternary profile inversions, including self-dual cases. Three inconsistent rational data sets must be rejected. The calculations require only the Python standard library.

~~~text
python -O -I moment_bound.py
python -O -I check_moments.py
python -O -I inverse.py
~~~

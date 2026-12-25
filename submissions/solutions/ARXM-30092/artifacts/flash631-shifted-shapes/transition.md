# Limit shapes for strict partitions weighted by shifted tableau counts

This note addresses [Worley’s Problem 5](https://theworld.com/~worley/Math/problem-notebook.pdf#page=2), also in [arXiv v3](https://arxiv.org/pdf/2509.25446v3#page=1). The six laws give three distinct curves. Four laws involving tableau counts give the same curve. Between the two kinds of behavior there is a family of limits indexed by the power of the tableau count times $\sqrt n$.

## Coordinates and result

Write $\lambda_1>\cdots>\lambda_\ell>0$ for a strict partition of $n$, and let $g_\lambda$ count its standard shifted tableaux without marks. Put $m=\sqrt n$. In row $i$ the columns run from $i$ to $i+\lambda_i-1$. Use horizontal coordinate $x=(j-i)/m$ and vertical coordinate $y=i/m$ increasing downwards. Thus the height at offset $x\ge0$ is

$$
F_\lambda(x)=\frac1m\#\{i:\lambda_i>mx\}.
$$

The graph is a step function of area one. In ordinary scaled column and row coordinates the boundary is $(x+F_\lambda(x),F_\lambda(x))$, up to the choice of cell edges. Fix $a>0$, let $\beta_n\ge0$, and put

$$
Z_n=\sum_{\lambda\vdash_{\rm strict} n} a^{\ell(\lambda)}g_\lambda^{\beta_n},
\qquad
\mathbb P_n(\lambda)=Z_n^{-1}a^{\ell(\lambda)}g_\lambda^{\beta_n}.
$$

**Theorem.** Suppose $t_n=m\beta_n\to t\in[0,\infty]$. There is a unique limiting height $F_{t,a}$. For every $\varepsilon>0$ there is a $c>0$ such that for all sufficiently large $n$,

$$
\mathbb P_n\!\left(\|F_\lambda-F_{t,a}\|_\infty\ge\varepsilon\right)
\le \exp[-c(m+n\beta_n)].
\tag{1}
$$

The expectation of the height converges uniformly too. For $t=0$ define $\gamma_a>0$ by

$$
\gamma_a^2=\int_0^\infty\log(1+ae^{-u})\,du.
$$

At the two endpoints the heights are

$$
F_{0,a}(x)=\frac{\log(1+ae^{-\gamma_a x})}{\gamma_a},
\qquad
F_{\infty,a}(x)=
\begin{cases}
\displaystyle\frac{\sqrt{8-x^2}-x\arccos(x/\sqrt8)}{\pi},
 &0\le x\le\sqrt8,\\
0,&x>\sqrt8 .
\end{cases}
\tag{2}
$$

The latter is independent of $a$. At each finite $t$ the height is positive for every finite $x$. For fixed $a$ different values of $t$ give different curves, and the curves vary continuously in the uniform norm on the extended parameter interval.

In the notebook $c_\lambda=2^{n-\ell(\lambda)}$. Removing a factor $2^n$ from all weights in the same law leaves the following cases.

| Weight | $\beta_n$ | $a$ | Limit |
|---|---|---|---|
| $1$ | $0$ | $1$ | $F_{0,1}$ |
| $c_\lambda$ | $0$ | $1/2$ | $F_{0,1/2}$ |
| $g_\lambda$ | $1$ | $1$ | $F_{\infty,1}$ |
| $g_\lambda c_\lambda$ | $1$ | $1/2$ | $F_{\infty,1}$ |
| $g_\lambda^2$ | $2$ | $1$ | $F_{\infty,1}$ |
| $g_\lambda^2 c_\lambda$ | $2$ | $1/2$ | $F_{\infty,1}$ |

The first two curves differ since $\gamma_a$ increases strictly with $a$ and gives the exponential decay rate. For cells with scaled coordinates tending to $(x,y)$, (1) gives limiting inclusion probability one if $y<F_{t,a}(x)$ and zero if $y>F_{t,a}(x)$. When $y=F_{t,a}(x)=0$, even beyond the support of the curve, uniform convergence alone cannot rule out a single exceptionally long row. The [longest-row argument](edge.md) treats that case separately.

## The variational formula

All integrals below use Lebesgue measure on the positive half-line unless a measure is specified. Let $\mathcal A$ consist of densities $0\le p\le1$ with $\int xp(x)\,dx\le1$. Write $F_p(x)=\int_x^\infty p(y)\,dy$. Define

$$
\begin{aligned}
h(v)&=-v\log v-(1-v)\log(1-v),\qquad 0\log0=0,\\
S_a(p)&=\int [h(p)+p\log a],\\
K(x,y)&=\log\frac{|x-y|}{x+y},\\
E(p)&=-\int x\log x\,p(x)\,dx
 +\frac12\iint K(x,y)p(x)p(y)\,dx\,dy.
\end{aligned}
$$

Diagonal values in the integral have measure zero. Allow $E=-\infty$ when the positive tail of the logarithmic moment diverges. Set $s=t/(1+t)$, with $s=1$ at infinity. Define $J_s=(1-s)S_a+sE$ on the densities with moment exactly one. For $s>0$ set $J_s=-\infty$ at smaller moments. For $s=0$ take $J_0=S_a$ on all of $\mathcal A$, even at infinite logarithmic moment.

The theorem uses the unique maximizer $p_s$ of $J_s$, up to equality almost everywhere, and $F_{t,a}=F_{p_s}$. The associated normalization is

$$
\lim_{n\to\infty}
\frac{\log Z_n-n\beta_n\log m}{m+n\beta_n}
=\max_{\mathcal A}J_s .
\tag{3}
$$

**Large deviations.** Under the same assumptions, the laws of $F_\lambda$ satisfy a large deviation principle on the space $\mathcal X$ of bounded real functions on $[0,\infty)$ with the uniform norm. This space contains both the discrete step functions and the continuous limits. The speed is $D_n=m+n\beta_n$ and the good rate function is

$$
I_s(F)=
\begin{cases}
\max_{\mathcal A}J_s-J_s(p),&F=F_p,\quad p\in\mathcal A,\\
+\infty,&\text{otherwise}.
\end{cases}
$$

Here $F_p$ determines $p=-F_p'$ almost everywhere. Good means that every finite sublevel set of $I_s$ is compact. For each closed $C\subseteq\mathcal X$ and open $G\subseteq\mathcal X$ the bounds are

$$
\begin{aligned}
\limsup_{n\to\infty}D_n^{-1}\log\mathbb P_n(F_\lambda\in C)
&\le -\inf_{F\in C} I_s(F),\\
\liminf_{n\to\infty}D_n^{-1}\log\mathbb P_n(F_\lambda\in G)
&\ge -\inf_{F\in G} I_s(F).
\end{aligned}
$$

We take $\log 0=-\infty$ and $\inf\varnothing=+\infty$. At $s=0$ a profile of area less than one can have finite rate. At every $s>0$ its rate is infinite.

## Compactness and energy bounds

Represent a partition by $\nu_\lambda=m^{-1}\sum_i\delta_{\lambda_i/m}$. Its first moment is one, its mass is at most $\sqrt2$ since $\ell(\ell+1)/2\le n$, and any interval of length $d$ has mass at most $d+1/m$. The continuous measures $p(x)\,dx$ in $\mathcal A$ satisfy the same interval bound without the error and the same total mass bound, since packing mass $M$ from zero upwards costs at least $M^2/2$ in first moment. For either type of measure the mass past $R$ is at most $1/R$. Consequently every sequence with $m\to\infty$ has a subsequence converging weakly to some $p(x)\,dx$ in $\mathcal A$. Indeed, the interval bound passes to the limit on open intervals and the moment bound follows by truncation. Heights converge uniformly along this subsequence by convergence at each fixed point, monotonicity on a finite grid and the tail bound. The same compactness holds within $\mathcal A$. We use the uniform distance on heights throughout.

For every $\delta>0$ and $0\le v\le1$,

$$
h(v)+v\log a\le \delta xv+\log(1+ae^{-\delta x}).
\tag{4}
$$

Maximizing the left side minus $\delta xv$ proves this inequality. The entropy integral over $x>R$ is therefore bounded above by $\delta+a e^{-\delta R}/\delta$ and below by $-|\log a|/R$. On a bounded interval, Jensen's inequality bounds the entropy from above by its value at the averages of $p$ on finitely many subintervals. For successive dyadic refinements these bounds converge to the integral by differentiation of integrals and bounded convergence. The averages are continuous under weak convergence here. This proves upper semicontinuity and boundedness of $S_a$ on $\mathcal A$.

Put $W=-K\ge0$. For $x,y>0$ we have

$$
W(x,y)\le \log(1+x)+\log(1+y)+\log^+(1/|x-y|),
\quad \log^+u=\max(0,\log u).
$$

The last term integrates against $p(y)\,dy$ to at most $2$ for every $x$. Thus the pair integral is finite, including for mixed pairs of densities in $\mathcal A$. Define the discrete energy $E_m(\nu_\lambda)$ by the same integrals as $E$ with the diagonal omitted in the double integral. Both energies are bounded above by a constant because $-x\log x\le1/e$ and $K\le0$.

If $\nu_\lambda\to p(x)\,dx$, then

$$
\limsup E_m(\nu_\lambda)\le E(p).
\tag{5}
$$

For the one-body term truncate $x\log x$ from above, pass to the limit and then remove the truncation. For the pair term multiply $W$ by continuous cutoffs supported inside $(0,\infty)^2$ and truncate it at height $B$, extending across the positive diagonal by $B$ before multiplication. The omitted diagonal now costs at most $B\sqrt2/m$. Weak convergence of the product measures and increasing cutoffs and truncations give (5). This proof also gives upper semicontinuity of the continuous energy.

If the limiting first moment is less than one by $d>0$, a sequence with first moments one has at least $d/2$ in first moment beyond each fixed $R>1$ eventually. This follows by testing the bounded function $\min(x,R)$. The cost in $\int x\log x$ is at least $(d/2)\log R$ there. Consequently along such a sequence the energies tend to $-\infty$, in both the discrete and continuous settings. This is why a positive energy coefficient rules out loss of area.

## Uniqueness and the endpoint formulas

For $x\ne y$ the series for the logarithm gives

$$
W(x,y)=2\sum_{k\ge1,\ k\ {\rm odd}}\frac{e^{-k|\log x-\log y|}}{k}.
$$

For a signed density $q=p-r$ with $p,r\in\mathcal A$, the series is absolutely integrable against $|q(x)q(y)|$ by the preceding bound. Push $q(x)\,dx$ forward under $u=\log x$ to a signed measure $\sigma$. Each exponential gives a nonnegative quadratic form because

$$
e^{-k|u-v|}=2k\int_{-\infty}^{\min(u,v)}
 e^{-k(u-z)}e^{-k(v-z)}\,dz .
$$

After integration the right side is an integral of a square. For $k=1$ it can vanish only when $\int_z^\infty e^{-u}\,d\sigma(u)=0$ almost everywhere in $z$. This tail is continuous at every finite $z$ since $\sigma$ has no atoms. Differences of tails then give $\sigma=0$. Hence $E$ is strictly concave on densities of finite energy. So is $S_a$ by the strict concavity of $h$.

Compactness and the upper bounds give a maximum for every $s$. A bounded compactly supported density of moment one, for instance $\mathbf1_{[0,\sqrt2]}$, gives a finite comparison value. In particular at $s>0$ a maximizing sequence must retain its moment. Strict concavity gives uniqueness.

At $s=0$ equality in (4) with $\delta=\gamma_a$ holds precisely for $p_0(x)=a/(e^{\gamma_a x}+a)$. Integration by parts gives $\int xp_0=1$ by the definition of $\gamma_a$. Thus $\max S_a=2\gamma_a$ and integrating $p_0$ gives (2).

For $s=1$ put $b=\sqrt8$ and consider

$$
p_1(x)=\pi^{-1}\arccos(x/b)\ \ (0<x<b),\qquad p_1(x)=0\ \ (x\ge b).
$$

This density is a mixture of indicators $\mathbf1_{(0,u)}(x)$ against $d\alpha(u)=du/(\pi\sqrt{b^2-u^2})$ on $(0,b)$. The mixing mass is $1/2$ and $\int u^2\,d\alpha(u)/2=b^2/8=1$. Define
$L(x)=-x\log x+\int K(x,y)p_1(y)\,dy$.
Integrating $K$ from $0$ to $u$ gives

$$
2x\log x-(x-u)\log|x-u|-(x+u)\log(x+u).
$$

The first term cancels the external term after mixing. Therefore $L(0)=0$ by continuity and

$$
L'(x)=-1-\frac1\pi\int_0^\pi\log|x-b\cos\theta|\,d\theta
$$

almost everywhere. This differentiation in integrated form follows by Fubini on compact $x$ intervals since the logarithmic singularity has uniformly bounded integral there as its center ranges over $[-b,b]$.

The average logarithm equals $\log(b/2)$ on $[0,b]$ and $\log((x+\sqrt{x^2-b^2})/2)$ above $b$. To see this, use the full circle average by symmetry and factor $z^2-2xz/b+1$ at $z=e^{i\theta}$. Each factor $z-r$ contributes $\log\max(1,|r|)$ to the average, by the power series for the logarithm inside the unit disk and factoring out $r$ outside. On the unit circle the same identity follows by radial limits, since for $1/2\le r<1$ the quantity $|1-re^{i\theta}|^2$ is bounded below by $1-\cos\theta$ and above by $4$.

Thus $L(x)\le -(1+\log(b/2))x$ with equality on $[0,b]$. For any competitor $p$ of unit moment and finite energy, expanding the quadratic term gives

$$
E(p)-E(p_1)\le\int L(x)(p(x)-p_1(x))\,dx\le0 .
$$

The first inequality uses positivity of $W$ as a quadratic form. The second uses equality on the support of $p_1$ and the moment constraint. This proves the claim for $s=1$ and integration gives the second curve in (2).

For completeness, $\int x\log x\,p_1(x)\,dx=\log(b/2)$. Indeed the mixture gives
$\int (u^2/2)(\log u-1/2)\,d\alpha(u)$.
Substitute $u=b\sin\theta$ and use
$\int_0^{\pi/2}\log\sin\theta\,d\theta=-(\pi/2)\log2$
from the double angle formula and reflection, and
$\int_0^{\pi/2}\cos(2\theta)\log\sin\theta\,d\theta=-\pi/4$
by parts. Since $2E(p_1)=\int Lp_1-\int x\log x\,p_1$, this gives
$\max E=-(1+\log 2)/2$.

## The finite transition

For $0<t<\infty$ maximize $S_a+tE$ on unit-moment densities. Its maximizer $p$ satisfies $0<p<1$ almost everywhere. Otherwise mix in a proportion $\eta$ of $p_0$. On a bounded set of positive measure where $p$ equals zero or one, $p_0$ stays away from both values. There the entropy exceeds the linear interpolation by at least $c\eta\log(1/\eta)$ per unit length for small $\eta$, by the formula for $h$. Elsewhere the entropy and energy are concave. The loss from linear interpolation of the two finite objective values is at most $O(\eta)$, a contradiction.

On the nested sets
$A_j=[1/j,j]\cap\{1/j\le p\le1-1/j\}$
use any bounded perturbation supported there with zero first moment. Small perturbations of either sign are allowed. Differentiation is justified by the bounds on $p$ there and integrability of $W$. The first variation therefore vanishes. On each $A_j$ of positive measure it follows that the derivative of the objective is a constant times $x$, by subtracting a multiple of $\mathbf1_{A_j}$ from arbitrary test functions to give zero first moment. The constants agree on overlaps. Hence for some $d\in\mathbb R$,

$$
\log\frac{p(x)}{1-p(x)}
=\log a-dx-tx\log x+t\int K(x,y)p(y)\,dy
\tag{6}
$$

almost everywhere. The integral is continuous for $x\ge0$ and vanishes at zero. In fact, uniformly for $0\le x\le R$, the contribution from $|x-y|\le r<1$ is bounded in absolute value by $2\int_0^r\log((2R+2)/u)\,du$ since $p\le1$. Off this strip use dominated convergence with the bound for $W$. Thus (6) gives a continuous representative with $p(0)=a/(1+a)$, also true at $t=0$.

The integral is $O(1+\log(1+x))$ in absolute value by the same bound for $W$. Dividing (6) by $x\log x$ at infinity gives the limit $-t$ for the scaled log odds, also valid at $t=0$ from the explicit formula. This distinguishes all finite parameters. Their positive tails distinguish them from the compactly supported endpoint.

For continuity let $s_j\to s$ and take any subsequential height limit of the maximizers. Upper semicontinuity gives a limiting objective at least the limsup of the maximal values. At $s=0$ use the uniform upper bound on $E$, and at $s>0$ use the lost-moment estimate and the common finite comparison value. Conversely, testing with $p_s$, which has finite energy even at $s=0$, gives the opposite bound on the liminf. Uniqueness and compactness give the asserted continuity.

**Converse.** For fixed $a>0$, the heights converge uniformly in probability to a deterministic function if and only if $\sqrt n\,\beta_n$ has a limit in $[0,\infty]$. Indeed, if the parameter fails to converge it has two distinct subsequential limits in this compact interval. The concentration theorem, proved below, gives distinct deterministic limits on the two subsequences, which is impossible under convergence in probability. Among the convergent cases the limiting height has bounded support precisely when $\sqrt n\,\beta_n\to\infty$.

## From shifted tableaux to discrete energy

The shifted dimension product is

$$
g_\lambda=\frac{n!}{\prod_i\lambda_i!}
\prod_{i<j}\frac{\lambda_i-\lambda_j}{\lambda_i+\lambda_j}.
\tag{7}
$$

Here is a verification by the recursion that deletes the largest entry of a tableau. Put $r_i=\lambda_i$. The ratio of the proposed product after reducing $r_i$ by one to the original product is $r_i B_i/n$, where

$$
B_i=\prod_{j\ne i}
\frac{(r_i-1-r_j)(r_i+r_j)}{(r_i-r_j)(r_i-1+r_j)}.
$$

A collision gives zero, while a final zero part can be dropped. These are exactly the restrictions on removing a corner from a shifted diagram. To check that the ratios sum to one, consider

$$
Q(z)=\prod_j\frac{(z-1-r_j)(z+r_j)}{(z-r_j)(z-1+r_j)}.
$$

The coefficient of $(z-r_i)^{-1}$ is $-2r_i B_i/(2r_i-1)$, and the coefficient at the paired pole $1-r_i$ is its negative by $Q(1-z)=Q(z)$. The coefficient of $z^{-2}$ at infinity is therefore $-2\sum_i r_i B_i$ by partial fractions. Direct expansion gives $-2\sum_i r_i$. This proves the recursion, and the empty product is one.

Using $\log k!=k\log k-k+O(\log(k+1))$, which follows by comparison with the integral of $\log x$, (7) gives uniformly

$$
\frac{\log g_\lambda-n\log m}{n}
=E_m(\nu_\lambda)+O\!\left(\frac{\log(m+1)}m\right).
\tag{8}
$$

Indeed $\sum_i\lambda_i\log\lambda_i=n\log m+n\int x\log x\,d\nu_\lambda$, and the pair term is exactly the off-diagonal integral times $n/2$. There are at most $\sqrt2m$ factorial errors from the rows.

## Counting and the upper bound

For any possible limiting height $F_p$ and any $\eta>0$, a sufficiently small uniform neighborhood $U$ of $F_p$ satisfies

$$
\limsup_{n\to\infty}\frac1m
\log\sum_{F_\lambda\in U}a^{\ell(\lambda)}\le S_a(p)+\eta.
\tag{9}
$$

To prove this, divide $(0,R]$ into finitely many intervals $I=(u,v]$. There are $N_I=\lfloor mv\rfloor-\lfloor mu\rfloor$ available sites in $I$ and $k_I=m(F_\lambda(u)-F_\lambda(v))$ occupied sites. For specified counts the weight on these sites is the product of $\binom{N_I}{k_I}a^{k_I}$. Use

$$
(N+1)^{-1}\exp(Nh(k/N))\le\binom Nk\le\exp(Nh(k/N)).
\tag{10}
$$

The binomial probability of $k$ successes at parameter $k/N$ is maximal among the $N+1$ probabilities, as follows by dividing consecutive terms. This proves both bounds, including the deterministic endpoints. There are only polynomially many count vectors at fixed subdivision. As the neighborhood shrinks, the upper bound for the log weight divided by $m$ on $(0,R]$ approaches at most
$\sum_I |I|[h(\bar p_I)+\bar p_I\log a]$,
where $\bar p_I$ is the average on $I$.

For the rest, sum over all finite sets of integers $j>Rm$ with total at most $n$. Their combined length weight is at most

$$
e^{\delta m}\prod_{j>Rm}(1+ae^{-\delta j/m}).
$$

This follows by multiplying each summand by $\exp(\delta(m-\sum j/m))\ge1$. The log divided by $m$ has limsup at most $\delta+a e^{-\delta R}/\delta$ by the geometric series. First choose $\delta$ small, then $R$ large, then refine the bounded intervals, and finally shrink $U$. The entropy tail estimate after (4) now proves (9).

Let $s_n=t_n/(1+t_n)$. The normalized log weight of an individual partition after removing $n\beta_n\log m$ is

$$
D_n^{-1}\log(a^\ell g_\lambda^{\beta_n}m^{-n\beta_n})
=(1-s_n)(\ell/m)\log a+s_n E_m(\nu_\lambda)+o(1).
$$

The error is uniform by (8). For any sequence of heights tending to $F_p$, the limsup of the energy contribution is at most $sE(p)$ when $s>0$ and the moment is one. It is $-\infty$ when $s>0$ and area is lost, and at most zero for $s=0$. These statements follow from (5) and the moment estimate. Each bound holds with arbitrary positive slack throughout some neighborhood for all sufficiently large $n$, since otherwise a contradicting sequence could be chosen in shrinking balls. At $-\infty$ one can use any finite negative bound.

Combining this neighborhood estimate with (9), counting the length weight only once, gives a local upper bound $J_s(p)$ with arbitrarily small slack for the normalized log of the summed weights. More precisely, for a closed set $C$ of heights in the uniform metric,

$$
\limsup_{n\to\infty}\frac1{D_n}
\log\sum_{F_\lambda\in C}a^\ell g_\lambda^{\beta_n}m^{-n\beta_n}
\le \sup_{p\in\mathcal A,\ F_p\in C}J_s(p).
\tag{11}
$$

Indeed the possible limiting heights in $C$ form a compact set. Cover it by finitely many of the neighborhoods just obtained, using an arbitrary common finite upper target above the supremum. All discrete heights in $C$ eventually lie in this union, by subsequential compactness. A finite sum adds a vanishing error on division by $D_n$. If there are no possible limits the sum is eventually empty.

## Lower bound at exact size

First fix any compactly supported density $p\in\mathcal A$ of moment one, supported in $[0,R]$. Let $L=\lfloor\sqrt m\rfloor$, and group sites $j/m$ into consecutive blocks of $L$ sites, starting with $j=1$ and stopping after covering $(0,R]$. Each block corresponds to the interval $I=((k-1)L/m,kL/m]$. Choose exactly

$$
k_I=\left\lfloor(1-m^{-1/4})m\int_I p(x)\,dx\right\rfloor
$$

sites in it. This is allowed since $p\le1$. Uniformly over all choices, the sum of their integer labels is

$$
(1-m^{-1/4})n+O_R(m^{3/2}).
$$

In fact the rounding of counts costs at most one site per block, with $O_R(\sqrt m)$ blocks and labels $O_R(m)$. Moving the prescribed mass within each block costs at most $L$ per site for $O(m)$ sites. Add the single integer part $J$ equal to the deficit. Then $J=m^{7/4}+O_R(m^{3/2})$, so it is positive and larger than every previously used label for all large $m$. Deleting the largest part recovers the choices. This gives distinct strict partitions of exactly $n$.

The block approximations converge weakly to $p(x)\,dx$ uniformly over choices, by the vanishing block width, total rounding error $O_R(m^{-1/2})$ in mass and vanishing thinning fraction. The extra atom has mass $1/m$. The sum of the length weights in this family is $a\prod_I\binom L{k_I}a^{k_I}$. By (10) its log divided by $m$ tends to $S_a(p)$. Indeed the error in log count is $O_R(\sqrt m\log m)$, the occupied fractions differ from the block averages by at most $m^{-1/4}+1/L$, and the block averages converge almost everywhere to $p$ by differentiation. All blocks lie in a fixed bounded interval.

The discrete energies converge to $E(p)$ uniformly over these choices. For the bounded sites the one-body integrand is continuous at zero with value zero. For the pair term write $R'=R+1$ and take $0<d<1$. For any bounded site $x$, strict spacing gives

$$
\frac1m\sum_{0<|y-x|\le d} W(x,y)
\le\frac2m\sum_{j=1}^{\lfloor md\rfloor}\log(2R'm/j)
\le 2d\big(1+\log(2R'/d)\big).
$$

The last inequality compares right endpoints with the integral of a decreasing function. The same bound holds for the limiting density. Away from this strip the kernel is continuous, including at either axis by setting it to zero there. A continuous cutoff vanishing for $|x-y|\le d/2$ and equal to one for $|x-y|\ge d$ gives convergence by weak convergence, followed by $d\downarrow0$. The added part costs $O_R(m^{-1/4}\log m)$ in the one-body integral. Its scaled position $J/m$ eventually exceeds $2R'$, so each interaction with a bounded site has magnitude at most $\log3$ and their combined energy is $O(1/m)$. These estimates apply to every sequence of block choices.

Let $G$ be open in $\mathcal X$. If $F_p\in G$ for the compactly supported density above, all the constructed heights eventually belong to $G$ by uniform convergence. The length count and (8) therefore give a lower bound $J_s(p)$ for the liminf in

$$
\liminf_{n\to\infty}\frac1{D_n}
\log\sum_{F_\lambda\in G}a^\ell g_\lambda^{\beta_n}m^{-n\beta_n}
\ge \sup_{p\in\mathcal A,\ F_p\in G}J_s(p).
\tag{12}
$$

To prove (12) for every target with $J_s(p)>-\infty$, truncate $p$ and put the missing first moment on a short interval. For $R>1$ take

$$
d_R=1-\int_0^R xp(x)\,dx,\qquad
B_R=\left(R+1,\sqrt{(R+1)^2+2d_R}\,\right],\qquad
p_R=p\,\mathbf1_{[0,R]}+\mathbf1_{B_R}.
$$

Then $\int_{B_R}x\,dx=d_R$, so $p_R$ has unit moment and $0\le p_R\le1$. Since $|B_R|\le 1/(R+1)$,
$\|F_{p_R}-F_p\|_\infty\le 1/R+|B_R|\to0$.
The added interval contributes $|B_R|\log a$ to $S_a$, so the entropy tail estimate gives $S_a(p_R)\to S_a(p)$. At $s=0$ this suffices even if $\int xp<1$ or $E(p)=-\infty$.

For $s>0$, $p$ has unit moment and finite energy. The added logarithmic moment is at most $d_R\log(R+2)$, which tends to zero since $d_R\log R\le\int_R^\infty x\log x\,p(x)\,dx$. The pair terms involving $B_R$ have absolute value $O(|B_R|(1+\log(R+2)))$ by the bound for $W$ integrated against $p_R$. The truncated integrals converge by absolute integrability. Hence $E(p_R)\to E(p)$ in this case.

For $F_p\in G$, fix $R$ large enough that $F_{p_R}\in G$ and apply the construction at this fixed $R$ as $n\to\infty$. Then let $R\to\infty$ and take the supremum over $p$. This proves (12), including when $s_n$ tends to zero arbitrarily slowly.

Taking $C=G=\mathcal X$ in (11) and (12) proves (3). Subtracting (3) from both bounds gives the large deviation principle. The set of heights $F_p$ for $p\in\mathcal A$ is compact, and $J_s$ is upper semicontinuous there by the entropy, energy and lost-moment bounds. Thus $I_s$ has compact sublevel sets. Its only zero is $F_{t,a}$, so its infimum on $\{F:\|F-F_{t,a}\|_\infty\ge\varepsilon\}$ is strictly positive. The closed-set bound gives (1). Since every height is bounded by $\sqrt2$, the expected uniform error tends to zero as well.

## Relation to earlier work and scope

[Bogachev, Theorem 5.6, Example 6.2 and equations (6.34)–(6.35)](https://arxiv.org/pdf/1111.3311#page=36) gives the two length-only curves by choosing the multiplicity bound one and the parameter $1$ or $1/2$. [De Stavola, Theorem 4.24](https://arxiv.org/pdf/1805.04065#page=113) and [Matsumoto and Śniady](https://link.springer.com/article/10.1007/s00029-020-0535-2) treat the shifted Plancherel limit. In our notation its exact probability is $2^{n-\ell}g_\lambda^2/n!$ by [Han and Xiong, equation (2.3)](https://irma.math.unistra.fr/~guoniu/papers/p103x4ddsc.pdf#page=6). Thus $Z_n=n!/2^n$ at $\beta_n=2$, $a=1/2$, consistent with the value of $\max E$ above.

[Dembo, Vershik and Zeitouni, Theorem 1 and Remark 1](https://cims.nyu.edu/~zeitouni/pdf/vershikcor0907.pdf#page=3) give the binary entropy rate for uniform strict partitions, including the possible loss of first moment. At $\beta_n=0$, multiplying weights by $a^\ell$ changes their rate by a continuous tilt because $\ell/m=F_\lambda(0)$ is uniformly bounded. One can see this directly by partitioning the range of $F(0)$ into small intervals for the upper bound and taking a small neighborhood of one profile for the lower bound. [Han and Xiong, Section 7, equation (7.7)](https://arxiv.org/pdf/2611.40999#page=33) use a counting comparison for ordinary diagrams with fixed powers of the ordinary dimension. The present argument derives the counting bounds directly and treats the unbounded logarithmic moment in the tableau weight. The varying-power transition and its large deviation principle in the uniform norm are proposed for further review. No claim of priority is made here.

The premise about ordinary partitions in the notebook needs a correction. The ordinary uniform shape in [Bogachev, equation (1.3)](https://arxiv.org/pdf/1111.3311#page=3) has an unbounded tail. The ordinary Plancherel shape in [Chapuy, Louf and Walsh, Theorem 2.1](https://arxiv.org/pdf/2206.11315#page=9) has bounded support in the scaled diagram. The argument for strict partitions uses neither an equality of those shapes nor an assumption about the largest individual part.

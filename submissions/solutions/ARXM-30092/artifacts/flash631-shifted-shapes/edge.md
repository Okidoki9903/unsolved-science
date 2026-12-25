# The longest row has a second transition

Use the strict partitions and notation of [the profile calculation](transition.md). In particular $m=\sqrt n$, $t_n=m\beta_n$, $b=\sqrt 8$, and the weight is $w(\lambda)=a^{\ell(\lambda)}g_\lambda^{\beta_n}$ with fixed $a>0$ and arbitrary $\beta_n\ge0$. Write $H=\log m$, $X=\lambda_1/m$ and

$$
V(x)=
\begin{cases}
0,&0\le x\le b,\\
x\,\operatorname{arcosh}(x/b)-\sqrt{x^2-b^2},&x>b.
\end{cases}
$$

**Theorem.** For $n>1$ let $z_n>0$ solve

$$
\gamma_a z_n + t_n V(z_n)=H.
\tag{13}
$$

Then $X/z_n\to 1$ in probability and in mean absolute error. This is a relative equivalent. The term $\gamma_a z_n$ does not assert a second-order correction when $t_n$ is large.

The left side is continuous and strictly increasing from zero to infinity. The following consequences describe the two scales.

- If $t_n\to0$, then $z_n\sim H/(\gamma_a+t_n\log H)$. In fact $z_n$ is between constant multiples of $H/\log H$ and $H$ for large $n$, so $\log z_n\sim\log H$.
- If $t_n\to t\in(0,\infty)$ then $X\sim H/(t\log H)$ in probability. At $\beta_n=0$ the scale is $H/\gamma_a$.
- If $t_n\to\infty$ but $t_n=o(H)$, the limiting height is zero beyond $b$, yet $X\to\infty$ in probability.
- If $t_n/H\to c\in(0,\infty)$, then $X$ tends to the unique $z>b$ with $V(z)=1/c$.
- If $t_n/H\to\infty$ then $X\to b$. This includes all four laws with a fixed positive power in Problem 5. Consequently a scaled cell at a fixed offset strictly beyond $b$ has inclusion probability tending to zero even in the first row.

All these conclusions follow from (13), since $V(x)=x\log x+O(x)$ at infinity. We prove the theorem by extracting subsequences on which both $t_n$ and $t_n/H$ converge in $[0,\infty]$.

## Cost of one merge

Write row lengths in scaled units, so sites have spacing $1/m$. A merge replaces two occupied sites $u,r$ by the unoccupied $u+r$, preserving the integer size. A split is the reverse operation. Use $u>r>0$. Write $P$ for the configuration before a merge and $Q$ for the result. With $\sigma$ the measure of the common sites, each of mass $1/m$, put

$$
L_\sigma(x)=-x\log x+\int_{y\ne x} K(x,y)\,d\sigma(y).
$$

The product (7) and the factorial estimate used in (8) give

$$
\frac1m\log\frac{g_Q}{g_P}
=L_\sigma(u+r)-L_\sigma(u)-L_\sigma(r)
-\frac1m K(u,r)+O(\log(n+1)/m).
\tag{14}
$$

The pair correction is $O(\log(n+1)/m)$ by integer spacing. The factorial error involves only three parts. To pass to weights, multiply (14) by $t_n$ and subtract $\log a$.

Two uniformity details matter here. First the integral of $W=-K$ is bounded by a universal constant at all positive lattice sites, omitting equality. For $x\le 4$, the bound for $W$ from the profile proof works since the discrete integral of $\log^+(1/|x-y|)$ is at most $2$ by right endpoint sums. For $x>4$, the portions $y<x/2$ and $y>2x$ contribute $O(1/x)$ together, by $W\le C\min(x,y)/\max(x,y)$ there and the first moment bound. The middle portion contains at most $2m/x$ sites. On either side its contribution is bounded by

$$
\frac1m\sum_{j=1}^{\lfloor 2m/x\rfloor}\log(3xm/j)
\le \int_0^{2/x}\log(3x/v)\,dv=O((1+\log x)/x).
$$

The same estimates hold for continuous densities bounded by one and of moment at most one, by integrating the decreasing bound nearest to $x$ first.

Second, if heights approach a fixed $F_p$, the interaction integrals converge uniformly at all lattice sites to $\int K(x,y)p(y)\,dy$. The preceding estimate removes large $x$ uniformly. For bounded $x$ remove large $y$ by the moment bound. The part with $|x-y|\le d$ on a bounded square is uniformly $O(d(1+|\log d|))$ by the spacing estimate in the lower bound of the profile proof. Use a continuous cutoff on the remaining square. Weak convergence then suffices, uniformly in $x$ by compactness and uniform continuity. The common sites have heights differing from either endpoint of a switch by at most $2/m$.

In particular, with $r\in[R,R+h]$ for fixed $R,h>0$, uniformly for $u>r$,

$$
\frac1m\log\frac{g_Q}{g_P}=-r\log u+O_{R,h}(1).
\tag{15}
$$

For $t_n\to\infty$ we will also use the more precise estimate on configurations approaching the limiting height. The computation of $L$ at $s=1$ gives $L(x)=-(1+\log(b/2))x-V(x)$. Thus whenever $r\le b$,

$$
\frac1m\log\frac{g_Q}{g_P}=-V(u+r)+V(u)+o(1).
\tag{16}
$$

Here and below, one can choose a deterministic sequence of tolerances $\rho_n\to0$ so that the event $G$ of being within $\rho_n$ of the limiting height has complement of probability at most $m^{-5}$. Indeed (1) gives this eventually for each fixed tolerance. Use successively $1,1/2,1/3,\ldots$ as the size crosses increasing thresholds. Estimates requiring convergence, including (16), hold uniformly if either endpoint is in $G$ by the sequence criterion. We call the ball of radius $\rho_n+2/m$ the enlarged event. Counts divided by $m$ on each fixed interval converge there to its limiting mass, with either endpoint convention.

## Two finite counting inequalities

Let $N_x$ count the sites at least $x$. Write $\mathbb E$ for the normalized expectation. We will compare levels $x<y$. In the following bounds each distinct choice of sites counts as an edge, so multiplicity is allowed.

**Upper bound.** Suppose each $Q\in G$ has at least $B m N_y(Q)$ splits. Suppose at most $C m N_x(P)$ of them arrive at each $P$ and $w(Q)/w(P)\le D$ on all these edges. Summing the weights over the edges in the two orders gives

$$
\mathbb E N_y\le (C/B)D\,\mathbb E N_x + 2m^{-4}.
\tag{17}
$$

The error uses $N_y\le\sqrt2m$ on $G^c$.

**Lower bound.** Now start at $P\in G$. Suppose it has at least $B m(N_x(P)-N_y(P))$ merges that increase $N_y$ by exactly one. Suppose each $Q$ receives at most $C m N_y(Q)$ such merges and $w(P)/w(Q)\le D$. Sum $w(P)/(1+N_y(P))$ over the edges. At $Q$ the denominator equals $N_y(Q)$ and cancels its multiplicity bound. Adding the contribution of one gives

$$
\mathbb E\!\left[\mathbf1_G\frac{1+N_x}{1+N_y}\right]\le 1+(C/B)D.
\tag{18}
$$

For consecutive steps let $A_i\ge1$ be upper bounds for the right sides of (18). A chain of $k\ge1$ steps satisfies

$$
\log(1+N_{x_k})
\ge\log(1+N_{x_0})-\sum_{i<k}\log A_i - O_{\mathbb P}(k).
\tag{19}
$$

Indeed on $G$ the positive part of the logarithm of each normalized ratio $((1+N_{x_i})/(1+N_{x_{i+1}}))/A_i$ has expectation at most one after inserting $\mathbf1_G$, by $\log^+ v\le v$. Thus the sum of these positive parts has expectation at most $k$. Markov's inequality gives the probabilistic error in (19). The ratios telescope on the *same configuration*. No independence is used.

## A bounded longest row in scaled coordinates

Suppose $t_n/H\to c\in(0,\infty]$, so the limiting density is $p_1$. For $c<\infty$ let $z$ solve $cV(z)=1$. Put $z=b$ when $c=\infty$.

For the upper bound fix $y_*>z$ and divide $[b,y_*]$ into a fixed number of equal steps of length $0<d<1$. For each step from $x$ to $y=x+d$, split every site $v\ge y$ into $u=v-r$ and $r\in[d-h,d]$, with fixed $0<h<d/2$. There are at least $B m$ choices per $v$ on $G$ for some $B>0$. Indeed the interval for $r$ has a positive fraction of holes since $p_1\le1/2$, and $u\ge x\ge b$ rules out only $o(m)$ choices by the limiting height at $b$. The two new sites are distinct since $b>d$. At the destination the inverse is determined by $u\ge x$ and $r$ in the fixed interval, giving at most $C m N_x$ possibilities.

Convexity of $V$ and (16) give
$D\le a^{-1}\exp[-t_n(V(y)-V(x+h)-o(1))]$
in (17). All the differences in parentheses have strictly positive limits. Choose $h$ so small that the sum of these differences, before the $o(1)$, exceeds $1/c$ (zero if $c=\infty$). This is possible by telescoping at $h=0$. There are only a fixed number of steps. Starting from $\mathbb E N_b\le\sqrt2 m$, (17) gives $\mathbb E N_{y_*}=o(1)$. This proves the upper bound.

The lower bound below $b$ follows from the profile. For $c<\infty$ and $b<y_*<z$ choose a small fixed $d>0$ and use the grid starting at $x_0=b-d/2$ with steps $d$ until the first $x_k\ge y_*$. Merge each $u\in[x_i,x_{i+1})$ with $r\in[d,d+h]$ for $0<h<d/2$ and $d<1$. There is positive limiting mass in this last interval, while collisions at $u+r\ge b+d/2$ exclude only $o(m)$ choices. Thus (18) applies with $B,C>0$ fixed independently of $n$. Each inverse choice specifies a site at least $x_{i+1}$ and $r$. By (16) and convexity,

$$
D\le a\exp[t_n(V(x_{i+1}+d+h)-V(x_{i+1})+o(1))].
$$

At $h=0$ the sum of these costs inside the exponential without $t_n$ or the errors is $V(x_k+d)-V(x_1)\le V(y_*+2d)$. First take $d$ small and then $h$ small to keep the sum strictly below $1/c$. On $G$ we have $\log(1+N_{x_0})=H+O(1)$ because $x_0<b$. Equation (19) now gives $N_{x_k}>0$ with probability tending to one. This proves the lower bound.

## A diverging longest row in scaled coordinates

Suppose $t_n=o(H)$. Now $z_n\to\infty$, $z_n=O(H)$, and

$$
\gamma_a z_n+t_n z_n\log z_n=H+o(H),\qquad t_n z_n=o(H).
\tag{20}
$$

Fix an auxiliary interval $[R,R+h]$ with $R\ge1$ and $0<h\le1$. Let $q$ be its mass under the limiting density along our subsequence. We use intervals with $0<q<h$.

For the upper bound use steps from $x$ to $y=x+R+h$ and split each $v\ge y$ using this interval for $r$. For the lower bound step from $x$ to $y=x+R$ and merge each $u\in[x,y)$ with an $r$ in this interval. In either direction the moved large site lies at or above $x$. Take a fixed starting point $A>R+h$ so that the following choices are possible.

1. If $t_n$ has finite limit, the limiting density is strictly between zero and one everywhere. Choose $A$ so large that $1/A<\min(q,h-q)/4$. At each step $x\ge A$, at most $m/A$ choices are excluded by collisions involving the other large site. Indeed there are at most $m/A$ occupied sites at least $A$ by the first moment. Also $N_A$ is of order $m$ on $G$ since the limiting tail there is positive.
2. If $t_n\to\infty$, use $R=1$, $0<h<1/4$. For the lower bound start at $A=b-1/2$. Every new large site lies above $b$, so collisions cost $o(m)$ choices and $N_A$ is of order $m$ on $G$. For the upper bound start instead at $A=b$. The new site is then at least $b$, with the same collision estimate. Only the trivial upper bound $N_A\le\sqrt2m$ is needed in this direction.

For a split the fraction of choices per large site, measured in units of $m$, is at least $(h-q)/2$ on $G$. The inverse multiplicity per large site is at most $2qm$ by the count in the enlarged event. For a merge the corresponding bounds are $q/2$ and $2(h-q)m$. Thus (17), (18) and (15) give, with a fixed $C_{R,h}$ independent of $n$ and the step,

$$
\begin{aligned}
\mathbb E N_{x+R+h}
&\le U(x)\,\mathbb E N_x+2m^{-4},
& U(x)&=\frac{4q}{a(h-q)}
\exp[-t_nR\log x+C_{R,h}t_n],\\
\mathbb E\!\left[\mathbf1_G\frac{1+N_x}{1+N_{x+R}}\right]
&\le B_*(x),
& B_*(x)&=1+\frac{4a(h-q)}{q}
\exp[t_n(R+h)\log x+C_{R,h}t_n].
\end{aligned}
\tag{21}
$$

For the second estimate use $u<x+R$ so replacing $\log u$ by $\log x$ changes the exponent by $O_{R,h}(t_n)$. In the first estimate $u\ge x$ gives the indicated inequality directly.

Fix $0<\epsilon<1$. Take the last upper grid point $Y_+$ at or below $(1+\epsilon)z_n$ and the first lower grid point $Y_-$ at or above $(1-\epsilon)z_n$. The names refer to the direction of proof. The corresponding step counts are $k_\pm$, with $k_+=Y_+/(R+h)+O(1)$ and $k_-=Y_-/R+O(1)$. For either grid, with step $D$ and last point $Y$,

$$
\sum_{i<k}\log(A+iD)=\frac{Y}{D}\log Y+O_{A,D}(Y).
\tag{22}
$$

This follows by integral comparison. For fixed $R,h,A$ the errors multiplied by $t_n$ are $o(H)$ by (20).

### Positive or infinite limit of $t_n$

Here $z_n=o(H)$. Use $R=1$ and take $h$ small enough that $(1+\epsilon)/(1+h)>1$ and $(1-\epsilon)(1+h)<1$. By (20)–(22),

$$
\sum_{i<k_+}\log U(A+i(1+h))
\le -\frac{1+\epsilon}{1+h}H+o(H),
\qquad
\sum_{i<k_-}\log B_*(A+i)
\le (1-\epsilon)(1+h)H+o(H).
$$

In the first recursion the coefficients eventually lie below one as $x$ increases, uniformly in large $n$ since $t_n$ is bounded below. The product of their positive amplifications on the initial bounded segment is at most $\exp(O(1+t_n))=\exp(o(H))$. Thus the accumulated errors in (17) are at most $2 k_+m^{-4}\exp(o(H))=o(1)$. The first sum gives $\mathbb E N_{Y_+}=o(1)$. The second and (19), with $k_-=o(H)$, give $N_{Y_-}>0$ with probability tending to one.

### Zero limit of $t_n$

Here losing a constant factor at every step of length one could change the answer. Take $h=1$, with $R$ large but fixed. From the explicit density $p_0$,

$$
\log(q/(1-q))=-\gamma_a R + O_a(1).
$$

The constant is independent of large $R$, by integrating $a/(e^{\gamma_a x}+a)$ on $[R,R+1]$. For fixed large $R$ the factors $U(x)$ are less than one for all steps when $n$ is large. Equations (21) and (22) give

$$
\begin{aligned}
\sum_{i<k_+}\log U(A+i(R+1))
&\le -\frac{R}{R+1}(\gamma_a Y_++t_nY_+\log Y_+)
+O_a(H/R)+o_R(H),\\
\sum_{i<k_-}\log B_*(A+iR)
&\le \gamma_a Y_-+\frac{R+1}{R}t_nY_-\log Y_-
+O_a(H/R)+o_R(H).
\end{aligned}
$$

The $O_a(H/R)$ terms come from bounded constants per step with $k_\pm=O_a(H/R)$ for all sufficiently large $n$. The errors involving the fixed grid origin and $C_{R,1}$ are $o_R(H)$, meaning $o(H)$ for each fixed $R$. In the second line the logarithm of one plus a positive term costs at most an extra $\log 2$ when that term is at least one, which holds here for large $R$.

By (20),
$\gamma_a Y_\pm+t_nY_\pm\log Y_\pm=(1\pm\epsilon)H+o_R(H)$.
Take $R$ sufficiently large. The first sum is at most $-(1+\epsilon/2)H$ and the second at most $(1-\epsilon/2)H$ eventually. The upper recursion gives $\mathbb E N_{Y_+}=o(1)$. On $G$, $\log(1+N_A)=H+O_{a,R,A}(1)$ for the lower recursion. By the expectation bound in (19), the probability that the sum of the positive errors exceeds $\epsilon H/4$ is at most $4 k_-/(\epsilon H)$. Thus

$$
\limsup_n\mathbb P\{X<(1-\epsilon)z_n\}
\le O_a(1/(\epsilon R)).
$$

The event on the left is independent of $R$. Letting $R\to\infty$ proves the lower bound. In all cases $X>(1+\epsilon)z_n$ requires $N_{Y_+}>0$ in the diverging regime. This proves convergence in probability.

## Convergence in mean

The upper recursions continue past their last grid points. In the bounded regime, use the same $d,h$ as for $y_*$, still starting each split from $v\ge x+d$. The cost $V(x+d)-V(x+h)$ increases with $x\ge b$. The hole bounds and (16) are uniform, so the coefficient in (17) is at most $1/2$ there eventually. In the diverging regime $U(x)$ in (21) is nonincreasing and is bounded by $1/2$ past $Y_+$ eventually, taking $R$ large in the zero limit case. In either regime start at the last upper point $Y$ with $\mathbb E N_Y=o(1)$, and denote the fixed upper step by $D$. Summing the recursion for at most $1+m/D$ further steps gives

$$
\mathbb E (X-Y)_+
\le D\sum_{0\le j\le m/D}\mathbb E N_{Y+jD}=o(1)
$$

since $X\le m$. In the bounded regime let $y_*$ decrease to $z$, and in the diverging regime let $\epsilon$ decrease to zero after dividing by $z_n$. Thus $\mathbb E(X/z_n-1)_+\to0$. The negative part is bounded by one and goes to zero in probability. This proves the mean assertion.

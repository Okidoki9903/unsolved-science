# Weighted visits and tree imbalance in critical beta splitting

## Model and notation

Let $H_m=\sum_{j=1}^m1/j$, $H_0=0$, and $c=6/\pi^2=1/\zeta(2)$. On the path from the root to a uniformly sampled leaf of the critical beta-splitting tree, a clade of size $m$ jumps to $m-d$ with probability $1/(dH_{m-1})$ for $d=1,\ldots,m-1$. State 1 is absorbing. Write $a(n,m)$ for the probability that the chain started at $n$ visits $m$, including its starting state. Thus $a(n,n)=1$. For fixed $m\ge2$, the known limit is $a(m)=cH_{m-1}/(m-1)$. [Model, equation (2), and Theorem 18](https://arxiv.org/html/2303.02529v3#S4.SS1)

Define $T_nf=\sum_{m=2}^n a(n,m)f(m)$ and $U_nf=\sum_{m=2}^n a(m)f(m)$. Since the chain is strictly decreasing, $T_nf$ is its expected accumulated reward before absorption. For any potential $F$ define $DF(m)=F(m)-\mathbb E[F(X_{\rm next})\mid X=m]$. Finite telescoping gives $T_n(DF)=F(n)-F(1)$.

The two claims contemplated by Ansatz 20 concern nonnegative polynomially bounded $f$. In the convergent case they assert $T_nf\to U_\infty f$. In the divergent case they assert $T_nf\sim U_nf$. [Original statement, §4.7](https://arxiv.org/html/2303.02529v3#S4.SS7)

## A bounded counterexample in the convergent case

Let $f(m)=1$ exactly at $m=2^j$ for $j\ge5$, and zero elsewhere. Then $H_{2^j-1}\le1+j\log2<1+j$, $c<1$, and $1/(2^j-1)\le(32/31)2^{-j}$. Consequently

$$
U_\infty f < \frac{32}{31}\sum_{j=5}^{\infty}\frac{j+1}{2^j}
=\frac{14}{31}<1.
$$

For every $n=2^j$ in the support, the starting state alone contributes one to $T_nf$. Hence the proposed convergence fails. More generally, for any nonnegative $f$ with finite $U_\infty f$, the proposed convergence would require $f(n)\to0$. To see this, retain the terms $2\le m\le M$ and the diagonal $m=n>M$, use pointwise convergence for the finite block and then let $M$ increase. The example demonstrates why the original growth bound does not ensure this necessity.

## A monotone counterexample in the divergent case

Take $d(m)=(m-1)/H_{m-1}$. This is a nondecreasing reward, bounded by $m-1$. It is the conditional mean decrement, since each of the $m-1$ possible jumps contributes $1/H_{m-1}$ to that mean. The total decrement of every path from $n$ to 1 equals $n-1$. In contrast the product $a(m)d(m)$ is the constant $c$, so for every $n\ge2$,

$$
T_n d=n-1,\qquad U_n d=c(n-1),\qquad
\frac{T_n d}{U_n d}=\zeta(2)=\frac{\pi^2}{6}.
$$

Both sums diverge with $n$. Their exact ratio differs from one. The Lean file proves uniqueness of the finite expected-cost recurrence and its value over exact rationals. The substitution of the published real constant $c$ and the limiting conclusion are made here. [Finite formal proof](Occupation.lean)

### Exact identities for an entire family of costs

For integer $r\ge1$ put $B_r(m)=\binom{m-1}{r}$ with zero for $m-1<r$. Then

$$
T_n\bigl(B_r/H_{m-1}\bigr)=\frac{\binom{n-1}{r}}{H_r},\qquad
U_n\bigl(B_r/H_{m-1}\bigr)=\frac{c}{r}\binom{n-1}{r}.
$$

The second equality follows from $\binom{m-1}{r}/(m-1)=\binom{m-2}{r-1}/r$ and the hockey-stick identity. For the first, set $N=m-1$. The identity

$$
\sum_{d=1}^N\frac{\binom Nr-\binom{N-d}r}{d}=H_r\binom Nr
$$

follows by comparing coefficients of $x^r$. Summing its left side over $r$ with weights $x^r$ gives $(1+x)^N\sum_{d=1}^N[1-(1+x)^{-d}]/d$. Summing its right side gives $\int_0^1[(1+x)^N-(1+tx)^N]/(1-t)\,dt$. Substitute $u=(1+tx)/(1+x)$ for $x>0$, expand $(1-u^N)/(1-u)$ as a finite geometric sum, and integrate to obtain the same expression. Polynomial identities on $x>0$ give equality of coefficients. This makes $DB_r(m)=H_r B_r(m)/H_{m-1}$, so telescoping gives the first equality.

## Two consequences for measures of tree imbalance

Use the unnormalized definitions in the source. At a split into $i$ and $m-i$ leaves the ordinary Colless index $C_n$ adds $|m-2i|$, and the quadratic index $Q_n$ adds $(m-2i)^2$. The ordered split law is $q_m(i)=m/[2H_{m-1}i(m-i)]$. For any binary tree and any per-vertex quantity, one can sum it by averaging along a uniformly chosen leaf's path with weight $n/m$ at a vertex of size $m$. In particular the expected sum of all internal vertex sizes equals $n\,\mathbb E L_n$, where $L_n$ is the tagged leaf's edge depth. [Published balance definitions and heuristics](https://arxiv.org/html/2303.02529v3#S4.SS9)

**Ordinary Colless.** At a split, $|m-2i|=m-2\min(i,m-i)$. The expected smaller child has size $m/(2H_{m-1})\sum_{i=1}^{m-1}1/\max(i,m-i)\le m/H_{m-1}$. Also $D\log m\ge(m-1)/(mH_{m-1})\ge1/(2H_{m-1})$, by $-\log(1-x)\ge x$. Telescoping therefore gives $T_n(1/H_{m-1})\le2\log n$ and the finite bounds

$$
n\,\mathbb E L_n-4n\log n\le\mathbb E C_n\le n\,\mathbb E L_n .
$$

The known $\mathbb E L_n\sim(3/\pi^2)\log^2 n$ then gives $\mathbb E C_n\sim(3/\pi^2)n\log^2 n$. [Tagged-depth asymptotics, Theorem 3](https://arxiv.org/html/2303.02529v3#S3.SS4)

**Quadratic Colless.** On every tree, $\sum_{\rm splits}i(m-i)=\binom n2$ because each unordered pair of leaves first separates at exactly one split. Consequently
$$
\mathbb E Q_n=nT_n(m)-2n(n-1).
$$

Set $F(m)=m\log m$. Direct expansion gives
$$
DF(m)=(m-1)+
\frac{A_m-(m-1)(H_{m-1}-\log m)}{H_{m-1}},\quad
A_m=\sum_{d=1}^{m-1}\psi(d/m),\quad
\psi(x)=-\frac{(1-x)\log(1-x)}{x}.
$$

The endpoint limits of $\psi$ are 1 and 0. It decreases because its derivative is $(x+\log(1-x))/x^2\le0$. Hence $A_m=m\int_0^1\psi(x)\,dx+O(1)$. The substitution $y=1-x$ and the geometric series give $\int_0^1\psi(x)\,dx=\sum_{j=2}^\infty j^{-2}=\zeta(2)-1$. Also $H_{m-1}-\log m=\gamma+O(1/m)$. With $b=\zeta(2)-1-\gamma$ it follows that

$$
DF(m)=(m-1)+b\,d(m)+O(1/H_{m-1}).
$$

Summing along the path, $T_n(m-1)=n\log n-b(n-1)+O(\log n)$ by the exact decrement identity and the preceding logarithmic bound. Since $T_n1=\mathbb E L_n$, this yields

$$
\mathbb E Q_n =
n^2\log n+(\gamma-1-\zeta(2))n^2+n\,\mathbb E L_n+O(n\log n).
$$

In particular the first-order coefficient is 1, the second-order coefficient is $\gamma-1-\zeta(2)\approx-2.0677184$, and the order $n\log^2n$ term has coefficient $3/\pi^2$. All logarithms are natural.

As a separate verification of the leading quadratic term, the total cophenetic index $\Phi_n$ counts the depths of the common ancestors of unordered leaf pairs. Every pair counts its common ancestor itself once more in the sum $\sum_{\rm internal}\binom m2$. This gives the deterministic identity $Q_n=2\Phi_n+S_n-n(n-1)$ with Sackin index $S_n=\sum_{\rm internal}m$. The source gives $\mathbb E\Phi_n\sim\frac12 n^2\log n$ and $\mathbb E S_n=n\,\mathbb E L_n$, which recover the leading coefficient independently. [Source §4.9.5](https://arxiv.org/html/2303.02529v3#S4.SS9.SSS5)

## Relation to subsequent results

Brandenberger and colleagues establish the convergent case for rewards $f(k)=O(k^{-\epsilon})$ with $\epsilon>0$, among other results. Svihla obtains occupation asymptotics for $k=o(\sqrt n)$. The bounded example here takes the value one on an infinite sparse set, and both counterexamples involve visits outside a fixed small-state window. Our conclusions concern the universal quantifiers in Ansatz 20. The separate question of optimal bounds on $|a(n,k)-a(k)|$ across all two-parameter regimes remains. [Brandenberger et al., §1.1](https://arxiv.org/html/2505.24821v3#S1.SS1) · [Svihla, 2026](https://arxiv.org/abs/2611.00347)

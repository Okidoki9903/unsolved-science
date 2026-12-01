# Rounding fractional words to balanced binary words

Let $M(n)$ be the minimum largest signed difference count over binary words of length $2n$ with exactly $n$ ones. For a fractional word $a\in[0,1]^{2n}$ with $\sum_i a_i=n$, put

$$
m_d=\sum_{\substack{0\le i<2n\\0\le i+d<2n}}a_i(1-a_{i+d}),\qquad
T=\max_{0<|d|<2n}m_d,\qquad V=\sum_i a_i(1-a_i).
$$

Write $D=4n-2$ and let $W=\max_{0<|d|<2n}m_d(1-m_d/n)$. For every $n\ge1$ and every such $a$,

$$
M(n)\le \min\left\{n,\ T+\sqrt{2W\log D}+\frac{\log D}{3}+\sqrt V\right\}.
$$

One can use the actual maximum lag variance for $W$ instead. Logs are natural. The proof below also gives a deterministic rational rounding algorithm and a randomized algorithm with an explicit failure bound.

Let $F_n=\min_a\max_{|d|<2n}m_d/n$, with the fractional zero lag included as in the [grid transfer](../theorem/README.md). The transfer gives $\mu\le F_n<\mu+1/n$, where $\mu=\lim_n M(n)/n$. The constant fractional word with height $1/2$ gives $F_n\le 1/2$. At an optimizer, $T\le nF_n$, $V=m_0\le nF_n$, and $W\le nF_n(1-F_n)$ since $x(1-x)$ increases on $[0,1/2]$. Hence, with $b_n=\min\{1/2,\mu+1/n\}$,

$$
0\le\frac{M(n)}{n}-\mu
\le \min\left\{1-\mu,\ \frac1n+
\sqrt{\frac{2b_n(1-b_n)\log(4n-2)}n}+
\frac{\log(4n-2)}{3n}+\sqrt{\frac{b_n}{n}}\right\}.
$$

The resulting upper estimate has leading coefficient at most $\sqrt{2\mu(1-\mu)}<0.687$ in front of $\sqrt{\log n/n}$. The last strict inequality follows from Haugland's published upper value below $0.380927$ and the exact rational inequality $2(0.380927)(1-0.380927)<0.687^2$. [Haugland, *The minimum overlap problem revisited*, 2016](https://arxiv.org/html/1609.08000)

## A single signed count has a Bernoulli sum distribution

First draw the $2n$ bits independently with $\Pr(X_i=1)=a_i$. A signed count at $d\ne0$ is $C_d=\sum_iY_{i,d}$ for $Y_{i,d}=X_i(1-X_{i+d})$ over the valid pairs. Its mean is $m_d$. At $d=0$ the binary count is zero.

Fix $d\ne0$. The edges $\{i,i+d\}$ form disjoint paths along residue classes modulo $|d|$. Put $q_e=a_i(1-a_{i+d})$ on each directed edge $e=(i,i+d)$. Expand $\mathbb E\prod_e(1+(z-1)Y_e)$. A chosen pair of adjacent edges has product zero because the shared bit is required to equal both 0 and 1. Chosen edges with distinct endpoints give independent events. Therefore

$$
\mathbb E z^{C_d}=Z_d(z-1),\qquad Z_d(u)=\sum_{A\text{ a matching}}u^{|A|}\prod_{e\in A}q_e.
$$

For a path on $\ell$ vertices use the real symmetric tridiagonal matrix $B$ with zero diagonal and off-diagonals $\sqrt{q_e}$. Expanding the determinant along an endpoint gives the recurrence $P_\ell(t)=tP_{\ell-1}(t)-q_{\ell-1}P_{\ell-2}(t)$, with $P_0=1$ and $P_1=t$. Splitting matchings by use of the last edge gives the same recurrence for $t^\ell Z_{\rm path}(-t^{-2})$. So $t^\ell Z_{\rm path}(-t^{-2})=\det(tI-B)$. Alternating signs on the vertices conjugate $B$ to $-B$. Its nonzero eigenvalues therefore occur in real pairs $\pm s_j$, and $Z_{\rm path}(u)=\prod_j(1+s_j^2u)$. The path components together contribute at most $n$ pairs. If any $s_j^2>1$, the probability generating function would vanish at $z=1-1/s_j^2>0$. At that value $\mathbb E z^{C_d}>0$, so all $s_j^2\le1$.

Consequently $C_d$ has the same law as a sum of at most $n$ independent Bernoulli variables with parameters $s_j^2$. Pad this list with zeros to length $n$. The parameters sum to $m_d$, and Cauchy–Schwarz gives $\operatorname{Var}(C_d)\le m_d(1-m_d/n)$. The original path edges give the exact variance.

$$
\operatorname{Var}(C_d)=\sum_e q_e(1-q_e)-2\sum_{\{e,f\}\text{ adjacent}}q_eq_f.
$$

The sum distribution concerns one fixed shift. It supplies no joint independence between shifts. Exact balance is imposed later. For instance, with $a=(1/2,1/2)$, the independently sampled mean count at $d=1$ is $1/4$, whereas the uniform balanced sampling with the same marginals gives mean $1/2$.

## Simultaneous count bound and repair

For a centered Bernoulli variable $Y$ and $\lambda\ge0$, the Taylor remainder identity and $Y\le1$ give

$$
e^{\lambda Y}-1-\lambda Y
=Y^2\int_0^\lambda(\lambda-t)e^{tY}\,dt
\le Y^2(e^\lambda-1-\lambda).
$$

Thus $\log\mathbb E e^{\lambda(C_d-m_d)}\le W(e^\lambda-1-\lambda)$ by the Bernoulli sum law. With $R=\max_{d\ne0}(C_d-m_d)$ over valid shifts, Jensen's inequality and the sum of the exponentials give

$$
\mathbb ER\le\frac{\log D+W(e^\lambda-1-\lambda)}{\lambda}.
$$

For $0<\lambda<3$, the power series gives $e^\lambda-1-\lambda\le\lambda^2/(2(1-\lambda/3))$, using $k!\ge 2\cdot3^{k-2}$ for $k\ge2$. For any $L>0$ and $W>0$, put $s=\sqrt{2L/W}$ and $\lambda=s/(1+s/3)$. Then $L/\lambda+W\lambda/(2(1-\lambda/3))=\sqrt{2WL}+L/3$. Use $L=\log D$ for the expected maximum bound. If $W=0$, every signed count is deterministic and $R=0$.

Let $S=\sum_i X_i$. Fix balance by flipping $|S-n|$ bits of the excess color. These can all be chosen among indices with $0<a_i<1$, since the fixed integral entries and $0\le a_i\le1$ leave enough positions of the excess color. A flip from 0 to 1 at index $i$ changes $C_d$ by $(1-X_{i+d})-X_{i-d}$, counting a missing term as zero. The magnitude is at most one. The repaired maximum is therefore at most $T+R+|S-n|$. Since $\mathbb E|S-n|\le\sqrt V$, some outcome meets the stated bound. A valid signed count cannot exceed $n$ even before repair, since the successful edges form a matching.

For a probabilistic implementation, take $0<\eta,\rho<1$ with $\eta+\rho<1$ and let $L=\log(D/\eta)$. Markov's inequality applied to each exponential and the union bound control $R$ by $\sqrt{2WL}+L/3$ with failure probability at most $\eta$. Chebyshev's inequality controls $|S-n|$ by $\sqrt{V/\rho}$ with failure probability at most $\rho$. Together, one draw and repair produce a balanced word of peak at most $T+\sqrt{2WL}+L/3+\sqrt{V/\rho}$ with probability at least $1-\eta-\rho$. A zero width for either term means that term is deterministic.

## Deterministic rounding

For rational heights and a rational tilt $z>1$, use the conditional expectations of the exact signed moments. Let $p$ be the current profile, with all chosen bits set to their chosen values and independent bits of means $p_i$ at the remaining positions. Write $Q_z(p)=\sum_d\mathbb E_p z^{C_d}$, summed over the $D$ nonzero shifts. When $V>0$ use the conditional potential

$$
\frac{Q_z(p)}{Q_z(a)}+
\frac{(\sum_i p_i-n)^2+\sum_i p_i(1-p_i)}{V}.
$$

It starts at 2. Both terms are conditional expectations of fixed random variables up to their normalizing constants, so some choice at each coordinate leaves the potential no larger. The completed peak before repair is at most $\lfloor\log_z(2Q_z(a))\rfloor$, and repair uses at most $\lfloor\sqrt{2V}\rfloor$ flips. The implementation checks these integers by exact comparisons. If $V=0$, the supplied word is already binary and balanced.

The exact moment is computed by a two-state scan along each path, keeping the total weight of configurations ending in 0 and in 1. Multiply a 1-to-0 transition by $z$ for $d>0$, and a 0-to-1 transition for $d<0$. At a fixed tilt the algorithm takes $O(n^3)$ rational arithmetic operations. For rational input the bit sizes are polynomial in the input and tilt lengths. A common denominator for the moment at each stage divides $\prod_i\operatorname{den}(a_i)\operatorname{den}(z)^{2n}$.

The same exponential estimate bounds $\log_z(2Q_z(a))$ by $T+\sqrt{2W\log(2D)}+\log(2D)/3$ at the real tilt from the previous section with $L=\log(2D)$. To select a rational tilt within one count of this estimate, try $z=1+k/(2n)^2$ for $1\le k\le20(2n)^2$ and minimize the capped integer bound. The ideal $z$ is less than $e^3<21$ and its logarithm is at least $1/(2n)$ since $W\le n/2$ and $L>1$. Rounding $z$ up by at most $1/(2n)^2$ increases its logarithm by at most the same amount. Since all signed counts are at most $n$, the numerator $\log(2Q_z(a))$ increases by at most $n$ times that log increment. The normalized bound increases by at most one. If $W=0$, then $Q_z(a)\le Dz^T$ and any rational $z>2D$ gives the integer bound $T$ before repair. This tilt selection retains the leading coefficient below $0.687$ with only rational arithmetic. The script rounds a supplied rational profile and tilt.

### Faster product estimate

The optional product method replaces $Q_z(p)$ by

$$
Q'_z(p)=\sum_d\prod_i\bigl(1+(z-1)p_i(1-p_{i+d})\bigr).
$$

The matching expansion gives $Q_z\le Q'_z$ for $z>1$, with equality at a binary word. At a single coordinate, each lag product has at most two varying factors, nonnegative affine factors of opposite slopes. Their product is concave, so the conditional potential still has a choice that leaves it no larger. At a fixed tilt, updating two factors per shift takes $O(n^2)$ rational arithmetic operations overall. In the exponential bound this method uses $\max_d\sum_e q_e(1-q_e)\le \max_d m_d(1-m_d/(2n))$. Its upper rate has leading coefficient below $0.786$ since $2(0.380927)-(0.380927)^2<0.786^2$.

## Replay and sources

Run the standard-library checker from this directory.

~~~sh
python -S -B check_binary_rate.py
~~~

The controls enumerate the literal independently sampled words for each test profile. They compare both signed moments with that enumeration, verify the exact variance and both bounds, exercise both deterministic choices, and force each direction of balance repair on all imbalanced words of lengths 2, 4, 6 and 8. To round a file, supply a JSON array of rational values such as $[0,1/3,2/3,1]$ encoded as <code>[0,"1/3","2/3",1]</code>.

~~~sh
python -S -B round_binary.py profile.json --tilt 3/2
python -S -B round_binary.py profile.json --tilt 3/2 --product
~~~

Putting the ones in a centered interval gives the elementary finite bound $M(n)\le\lceil n/2\rceil$. At each signed lag the zeros that contribute lie on one side of the interval. Swinnerton-Dyer's characterization identifies the limiting binary ratio with the continuum infimum. Haugland's 1996 and 2016 continuum constructions gave upper estimates of $0.382002\ldots$ and $0.380926\ldots$ for that limit. [Haugland 1996](https://doi.org/10.1006/jnth.1996.0064) · [Haugland 2016](https://arxiv.org/html/1609.08000) · [White 2023, §1](https://arxiv.org/html/2201.05704v1#S1)

The elementary estimate in this submission gives the same order of error with leading coefficient 1 by bounded differences and balance repair. The matching polynomial sharpens that coefficient and gives exact lag moments for the deterministic algorithm. The full 1996 article was unavailable for comparison through the publisher and the author's archive, so historical priority for the rate remains open. [Elementary estimate](../theorem/README.md#an-elementary-reverse-estimate-for-ordinary-binary-words) · [Haugland's publication list](https://www.neutreeko.net/publications.htm)

The real-rooted matching polynomial belongs to the setting of Heilmann and Lieb. The elementary tridiagonal proof above covers the weighted paths needed here. The exponential argument is the Bernoulli form of Bennett's bound. [Heilmann and Lieb 1972](https://doi.org/10.1007/BF01877590) · [Bennett 1962](https://doi.org/10.1080/01621459.1962.10482149)

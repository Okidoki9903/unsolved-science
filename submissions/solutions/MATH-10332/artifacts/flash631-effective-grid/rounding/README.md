# Balanced rounding of fractional overlap profiles

Let $n,q\ge1$ be integers. A profile $a\in[0,1]^{2n}$ is balanced if $\sum_i a_i=n$. For each signed shift $|k|<2n$ put

$$T_k(a)=\sum_{0\le i,i+k<2n}a_i(1-a_{i+k}),\qquad P(a)=n^{-1}\max_k T_k(a).$$

Let $F_n$ minimize $P$ over balanced profiles and let $F_{n,q}$ impose in addition $qa_i\in\mathbb Z$ for every $i$. Both minima exist. Independent rounding and balance repair give

$$0\le F_{n,q}-F_n\le\frac1q\min\!\left(1,\frac{\sqrt{\log(4n-1)}+1/\sqrt2}{\sqrt n}\right). \tag{1}$$

A bound from partial coloring also gives

$$F_{n,q}-F_n\le\frac{28}{q\sqrt n}+\frac{2}{q^2}.\tag{2}$$

In particular $q=\lceil29\sqrt n\rceil$ suffices for rounding error below $1/n$. The elementary bound (1) gives a smaller numerical denominator whenever $\sqrt{\log(4n-1)}+1/\sqrt2<29$. Together with $0\le F_n-\mu<1/n$, either denominator meeting the rounding target gives a fully finite optimization within $2/n$ of the continuum constant. The estimates concern a global minimum of the rational search. [Continuum transfer and the $1/n$ spatial error](../theorem/README.md)

## Independent rounding with exact repair

The following proof works for any starting profile. Write $qa_i=\ell_i+r_i$ with $0\le r_i<1$. Set $R=\sum_i r_i\in\mathbb Z$, $m=\#\{i:r_i>0\}$, and $V=\sum_i r_i(1-r_i)$. When $m=0$ use the original profile. Otherwise take independent Bernoulli variables $B_i$ with means $r_i$, including the deterministic zeros. Put $Y_i=(\ell_i+B_i)/q$ and $S=\sum_i B_i$. Each $Y_i$ lies in $[0,1]$.

For $k\ne0$, the factors of each product use different independent variables, so $\mathbb E T_k(Y)=T_k(a)$. At zero, the repeated variable gives

$$\mathbb E T_0(Y)=T_0(a)-V/q^2.$$

Changing a single height by $d$ changes any $T_k$ by at most $|d|$. At $k\ne0$, its derivative in $a_i$ is $(1-a_{i+k})-a_{i-k}$, with each missing endpoint term omitted. At $k=0$, it is $1-2a_i$. All these derivatives lie in $[-1,1]$ on the cube. Thus the bounded difference when a single $B_i$ changes is $1/q$.

For $\lambda>0$, the bounded-differences exponential estimate gives

$$\mathbb E\exp\{\lambda(T_k(Y)-\mathbb ET_k(Y))\}\le\exp\{\lambda^2 m/(8q^2)\}.$$

Indeed, exposing the independent variables one at a time gives conditional martingale increments of range length at most $1/q$; successive applications of Hoeffding’s exponential lemma give this bound. Since a maximum of exponentials is at most their sum, Jensen’s inequality and minimization over $\lambda>0$ give

$$\mathbb E\max_k (T_k(Y)-\mathbb ET_k(Y))\le q^{-1}\sqrt{m\log(4n-1)/2}.$$

No independence between the different shifts is needed. [Hoeffding, *Probability inequalities for sums of bounded random variables*](https://doi.org/10.1080/01621459.1963.10500830) · [McDiarmid, *On the method of bounded differences*](https://www.cambridge.org/core/books/abs/surveys-in-combinatorics-1989/on-the-method-of-bounded-differences/AABA597B562BDA7D89C6077E302694FB)

If $S>R$, reverse any $S-R$ upward choices. There are $S$ of them. If $S<R$, reverse any $R-S$ downward choices among the $m$ nonintegral entries. There are $m-S\ge R-S$ because $R\le m$. In both cases the modified entries remain in their original floor/ceiling pair; in particular none passes through height zero or one. The resulting $Z$ satisfies $\sum Z_i=(\sum\ell_i+R)/q=n$. Repair increases the raw peak by at most $|S-R|/q$ in each realization. Cauchy–Schwarz gives $\mathbb E|S-R|\le\sqrt V$ by independence. Some balanced outcome therefore satisfies

$$ P(Z)-P(a)\le\frac{\sqrt{m\log(4n-1)/2}+\sqrt V}{nq}. \tag{3}$$

Take a minimizing $a$, use $m\le2n$ and $V\le n/2$, and combine with deterministic largest-remainder rounding. That rule rounds up the $R$ largest fractions, with total absolute error at most $n/q$, as proved in the linked continuum argument. The coordinate bound above then gives the other term $1/q$ in (1). The final repair can introduce dependence. Its entire effect was charged pointwise, after evaluating the independent expectations.

## An alternative bound without the logarithm

For each lag let $v_k$ be the gradient of the raw $T_k$ at the fixed initial $a$, including the lag-zero row. Every entry has magnitude at most one. We show that the fractional residuals $r$ can be rounded to bits $z$ so that $\sum_i z_i=R$, integral entries stay fixed, and

$$|\langle v_k,z-r\rangle|<28\sqrt n\quad\text{for all }k. \tag{4}$$

Use the partial coloring lemma of Lovett and Meka. In dimension $s$ its input is a starting vector in $[-1,1]^s$, real rows $v_j$ and nonnegative thresholds $c_j$ with $\sum_j e^{-c_j^2/16}\le s/16$. Its output moves each row by at most $c_j\|v_j\|_2$ and brings at least half the coordinates arbitrarily close to $\{-1,1\}$. For the existence statement used here those endpoints may be taken exact. Indeed, take approximations tending to zero, choose a convergent subsequence in the compact cube, and then a subsequence with the same set of endpoint coordinates and signs. All row inequalities are closed. [Lovett and Meka, *Constructive Discrepancy Minimization by Walking on the Edges*, Theorem 4](https://arxiv.org/pdf/1203.5747)

Start with the residuals in $[0,1]$. At a stage with $s\ge32$ unfixed coordinates rescale them to $[-1,1]$ by $u\mapsto2u-1$. Restrict the $4n-1$ fixed gradient rows to these coordinates and give each threshold $c=4\sqrt{\log(128n/s)}$. Give the all-ones row threshold zero. The sum of the required exponentials is at most $1+s/32\le s/16$. The step preserves the exact sum and fixes at least half the remaining coordinates. Returning to $[0,1]$ divides the row movement by two, so every gradient row changes by at most $2\sqrt{s\log(128n/s)}$.

At stage $j$ one has $s\le2n\,2^{-j}$. The function $s\log(128n/s)$ increases on $0<s\le2n$. Write $b=1/\sqrt2$. Summing over all stages and applying Cauchy–Schwarz with weights $b^j$ bounds the row change by

$$
2\sqrt{2n}\sum_{j\ge0}b^j\sqrt{\log64+j\log2}
\le4(1+\sqrt2)\sqrt{(7+\sqrt2)\log2}\,\sqrt n<24\sqrt n .
$$

Here $\sum_j b^j=1/(1-b)$ and the mean index with these weights is $b/(1-b)=1+\sqrt2$. The final inequality follows from $\sqrt2<1.42$ and $\log2<0.7$. When fewer than 32 coordinates remain, their sum is still an integer. Largest-remainder rounding keeps this sum and has total absolute error at most $s/2$, using $2R'(s-R')/s\le s/2$ for the sum $R'$ of these fractions. This costs at most $\min(n,16)\le4\sqrt n$ in every gradient row. If there are no remaining coordinates there is no cost. This proves (4).

Put $d=z-r$ and $Z=a+d/q$. The exact expansion for every signed lag is

$$T_k(Z)-T_k(a)=q^{-1}\langle v_k,d\rangle-q^{-2}\sum_{0\le i,i+k<2n}d_i d_{i+k}.$$

The last sum in absolute value is at most $\sum_i d_i^2\le2n$, by $2|uv|\le u^2+v^2$. The expansion also holds at zero, where the quadratic correction is nonpositive. Divide by $n$ and use (4) to obtain (2). For $q\ge29\sqrt n$, $28/29+2/29^2<1$. The compactness step establishes existence without a runtime estimate.

## A small exact obstruction

For $n=1$ write $a=(x,1-x)$ and use symmetry to take $x\le1/2$. The peak is $\max(2x(1-x),(1-x)^2)$, with minimum $4/9$ at $x=1/3$. For $q\equiv2\pmod3$ the nearest candidates are $x=1/3-2/(3q)$ and $x=1/3+1/(3q)$. On the first branch the peak decreases up to $1/3$, and on the second it increases. Substitution shows the second candidate wins, giving

$$F_{1,q}-F_1=\frac{2(q-1)}{9q^2}\qquad(q\equiv2\bmod3).$$

Thus a bound of order $1/q^2$ alone cannot hold for every order and denominator. The obstruction uses the zero shift, which is essential for fractional profiles.

The Python controls use exact rational arithmetic to enumerate the rounding choices in six small profiles, including cases with both zero and unit heights. They check each lag expectation, the two directions of balance repair, the quadratic expansion, and the displayed one-order formula for 40 denominators. Run **python -B check_rounding.py**. [Exact controls](check_rounding.py)

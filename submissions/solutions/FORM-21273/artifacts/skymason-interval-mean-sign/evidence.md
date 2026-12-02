# An exact sign check for two interval means

Qi and Guo proved the upper bound in *Taiwanese Journal of Mathematics* 7 (2003), 229–237. Sun’s Theorem 1.2(ii), p. 42 in *Communications in Mathematical Analysis* 1 (2006), displays a reversed first sign on $0<r<4/5$. Here is a short derivation and a rational witness.

Fix $a>0$, let $U$ be uniform on $[0,1]$, and write $X=a+sU$ for $s>0$. Set $M_r(s)=(E[X^r])^{1/r}$ and $G(s)=\exp(E[\log X])$. The ratio of power means on the short and long intervals is the first term in (1.4). The corresponding ratio of geometric means is the middle term. The common factor $e^{-1}$ in the explicit formula for $G$ cancels.

For $r>0$, differentiate under the integral (the integrands and their derivatives are bounded in a neighborhood of each fixed $s$). The result is

$$\frac{d}{ds}\log\frac{M_r(s)}{G(s)}
=\frac{\operatorname{Cov}(X^r,U/X)}{E[X^r]}.$$

Both $X^r$ and $U/(a+sU)$ strictly increase with $U$. For independent copies, twice the covariance equals the expected product of their two differences, which is strictly positive. Thus for $0<s<t$ we get $M_r(s)/M_r(t)<G(s)/G(t)$. At fixed $s,t$, taking $r$ down to zero makes each power mean converge to its geometric mean, proving sharpness.

With $a=1$, $b=4$ and $b+\delta=16$, take $r=1/2$. The means of $\sqrt{x}$ on the short and long intervals are $14/9$ and $14/5$. The ratio of their squares is $25/81$. The geometric-mean ratio is $2^{8/3-64/15}=2^{-8/5}$. Raising the positive quantities to the fifth power reduces the first comparison to $256\cdot25^5<81^5$. The second comparison in the printed chain holds for these parameters.

[Qi and Guo (2003)](https://doi.org/10.11650/twjm/1500575060) · [Sun (2006), p. 42](https://www.ripublication.com/cma_files/cma1006.pdf#page=2)

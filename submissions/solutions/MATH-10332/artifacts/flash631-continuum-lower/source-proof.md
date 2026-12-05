# From the published matrix to the signed overlap inequality

Here $f:[0,2]\to[0,1]$ and $g=1-f$ each have unit integral. Extend them by zero and write $z=f-g$, $C(t)=\int f(x)g(x+t)\,dx$, and $h=-\int_0^2(x-1)z(x)\,dx$. The profile is arbitrary and measurable. Superscripts T denote transpose.

## Random grid

Write $G=n$ for the source leaf's grid parameter and $\Delta=2/G$. For $u$ uniform on $[0,1]$, divide the line into cells $I_i=[(i-u)\Delta,(i+1-u)\Delta]$. For $i=0,\ldots,G$, set $c_i=|I_i\cap[0,2]|/\Delta$ and $Z_i=\Delta^{-1}\int_{I_i}z$. Put $\delta=u-\tfrac12$. The endpoint cell lengths are $c_0=\tfrac12-\delta,\ c_G=\tfrac12+\delta$; every interior $c_i$ is one. We have $|Z_i|\le c_i,\ \sum Z_i=0$. All other indices have $c_i=Z_i=0$.

Set $\Lambda(t)=\max(1-|t|,0)$ and $T_\Delta(x)=\Delta^{-1}\Lambda(x/\Delta)$. Two points a displacement $x$ apart fall in cells whose indices differ by $j$ with probability $\Lambda(x/\Delta-j)$. Integrating their contributions proves

$$
\mathbf E\sum_i(c_i+Z_i)(c_{i+j}-Z_{i+j})
=\frac4\Delta(T_\Delta*C)(j\Delta).
$$

This calculation uses the direction $f$ at the left argument, $g$ at the shifted argument. For a cap $\Omega$, each convolution on the right is at most $I_j\Omega$, with $I_{\pm G}=1/2$ and $I_j=1$ otherwise. The endpoint half follows by integrating the area-one tent only over $[-2,2]$.

## The moment estimate in the certificate

Put $v_i=-2(2i+1-G)/G^2$ and $H(u)=\sum_i v_iZ_i$. The midpoint of each random cell is its unshifted midpoint minus $u\Delta$. Because $\sum_i Z_i=0$, that common shift cancels. At each fixed point of the interval, the random midpoint equals the point in expectation. Hence $\mathbf EH=h$. Shifting the grid by a whole cell shows $H$ is periodic in $u$. For any bounded measurable spin it is absolutely continuous, as a sum of differences of an absolutely continuous primitive.

Extend $z$ periodically here just for the variance calculation. Set $P(u)=G^{-1}\sum_{i=1}^G z((i-u)\Delta)$. Differentiating the cell integrals and telescoping gives $H'(u)=-(4/G)P(u)$ almost everywhere. Periodically extend $P$ to a function $\bar P(x)$ on the physical line by $\bar P((i-u)\Delta)=P(u)$. Its integral on every width-$\Delta$ interval is zero. At each offset it is the mean of the $G$ sampled values. Thus, with squared norm averaged over the physical interval, orthogonal decomposition gives $\|z-\bar P\|^2=\|z\|^2-\mathbf E P^2\le1-\mathbf E P^2$.

The $G$ full periodic bins have means $Z_1,\ldots,Z_{G-1},Z_0+Z_G$. They are also means of $z-\bar P$. Jensen's inequality in those bins gives $G^{-1}\mathbf E Q\le1-\mathbf E P^2$, where $Q=(Z_0+Z_G)^2+\sum_{i=1}^{G-1}Z_i^2$. The period-one Poincaré inequality $\operatorname{Var}H\le(4\pi^2)^{-1}\mathbf E|H'|^2$ follows by comparing the nonzero Fourier coefficients of a periodic function and its derivative. Combining these statements gives the specific sign and constant used below,

$$
\mathbf EH^2+\frac4{\pi^2G^3}\mathbf E Q\le h^2+\frac4{\pi^2G^2}.
$$

## Extracting the signed inequality

Use the leaf's possibly negative weights $\mu_j$ and set $N_+=\sum_jI_j\max(\mu_j,0)>0$, $\Phi=\sum_j\mu_j(T_\Delta*C)(j\Delta)$. Define

$$
W_{ik}=(\mu_{k-i}+\mu_{i-k})/G,\qquad
K_{ik}=(\mu_{k-i}-\mu_{i-k})/G .
$$

The grid identity expands to $4\Phi=\mathbf E[c^TWc+2Z^TKc-Z^TWZ]$. To compute $T=\mathbf E[c^TWc]$, the entries $\mathbf E[c_ic_j]$ equal $1$ for interior pairs, $1/2$ for one boundary and one interior cell, $1/3$ for a squared boundary, and $1/6$ for the two distinct boundaries.

For the vector $(1,\delta,Z)$, the source verifies positive definiteness of a matrix with quadratic polynomial

$$
\gamma_0+\gamma_1\delta+\gamma_2\delta^2
+2Z^TKc-Z^TWZ+\alpha H^2-\beta H
+\alpha bQ+\sum_i\lambda_i Z_i^2-\sum_r e_r P_r
+(s_0+2s_1\delta+\nu^TZ)\sum_i Z_i.
$$

Here $\alpha,\lambda_i,e_r\ge0$, and $b$ is the downward-rounded dyadic lower bound for $4/(\pi^2G^3)$. The source also uses the upward rational bound $V\ge4/(\pi^2G^2)$. The last product vanishes. Write $E_r$ for the listed constant with $\mathbf E P_r\ge-E_r$. Each cut has a direct justification.

* For signed odd groups of sizes $m=3,5,7,9$, the sum of signed pair products is at least $-(m-1)/2$. This multilinear polynomial has a minimum at a cube corner, where the square of the odd signed sum is at least one. For a wrapped group, the first variable $Z_0\pm Z_G$ also lies in $[-1,1]$. Each other variable in that group uses a distinct interior index.
* Boundary pair products are bounded by $c_i c_j$ in absolute value. The interior and wrapped products of two terms $1\pm Z$ are nonnegative.
* The three offset-dependent cut types expand products $(c_b\pm Z_b)(1\pm Z_i)$ and $(c_0\pm Z_0)(c_G\pm Z_G)$. The omitted terms have expectations $1/2$ or $1/6$. The $\delta Z_i$ terms remain in the matrix with the signs given by the two endpoint lengths.

Taking expectations, using $\mathbf E\delta=0,\ \mathbf E\delta^2=1/12$, the moment inequality, and $\mathbf E Z_i^2\le\mathbf E c_i^2$, yields

$$
4\Phi\ \ge\ T-\gamma_0-\gamma_2/12-\sum_i\lambda_i\mathbf Ec_i^2
-\alpha V-\sum_r e_rE_r-\alpha h^2+\beta h.
$$

The right side is concave in $h$, so each leaf's lower bound is the smaller of its two endpoints divided by $4N_+$. This establishes $\Phi/N_+\ge L$ for that leaf, which retains the full signed functional. Replacing the bounds on the moment and diagonal terms by their actual values recovers precisely the two slack terms in equation (2) of the main proof.

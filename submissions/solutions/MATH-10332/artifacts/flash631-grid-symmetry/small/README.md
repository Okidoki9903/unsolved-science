# Exact optima for two, four, six and eight equal cells

Let $N=2n$ and take heights $a_i\in[0,1]$ with $\sum a_i=n$. At signed lag $d$, sum $a_i(1-a_{i+d})/n$ over the indices for which both terms belong to the word. The peak includes lag zero. Its minimum $F_n$ satisfies

$$F_1=\frac49,\quad F_2=\frac25,\quad F_3=\frac7{18},\quad F_4=\frac{5+t}{16}
=0.38507170948721176718\ldots,$$

where $t$ is the unique root in $(1.16114,1.16115)$ of

$$9559t^4-33880t^3+41360t^2-18768t+1692=0.$$

Each order has exactly two minimizing profiles, exchanged by complementation. They are symmetric at orders 2 through 4. Jan Kristian Haugland previously listed profiles at all four sizes, including the eight-cell decimal profile with peak below $0.385071709487211768$. His profiles and their reported active lags are the earlier constructions. The arguments below establish optimality among all balanced fractional profiles on the respective grids. Haugland counts cells as $N$, so his entries 2, 4, 6 and 8 correspond to $F_1,F_2,F_3,F_4$. [Haugland’s table](https://www.neutreeko.net/mop/index.htm) · [Two cells](https://www.neutreeko.net/mop/002.htm) · [Four cells](https://www.neutreeko.net/mop/004.htm) · [Six cells](https://www.neutreeko.net/mop/006.htm) · [Eight cells](https://www.neutreeko.net/mop/008.htm) · [His continuum formulation](https://arxiv.org/abs/1609.08000)

## Two and four cells

With two cells put $r=\max(a_0,a_1)$. Balance gives $a_0+a_1=1$ and $1/2\le r\le1$. The peak is the larger of $r^2$ and $2r(1-r)$. The first increases and the second decreases over this interval. Their unique intersection is $r=2/3$, giving peak $4/9$.

For four cells write their deviations from $1/2$ as $(u+v,-u+w,-u-w,u-v)$. This represents every balanced word and gives $|v|,|w|\le1/2$. Write $H_0$ for the zero-lag overlap and $H_1$ for the larger overlap at the two first lags. Expansion gives

$$H_0+4H_1-2=w^2-4vw-v^2+2|v|.$$

Let $V=|v|$, $W=|w|$. When $W\ge V$, the right side is at least $(W^2-V^2)+2V(1-2W)\ge0$. When $W<V$ it is at least $2V(1-2V)+(V-W)(3V-W)>0$. Hence the weighted average is at least $2/5$. Equality requires $v=w=0$ or $v=w=\pm1/2$. In the latter case admissibility forces $u=0$, and one signed distance-2 overlap is 1. In the former case $H_0=1/2-2u^2$ and $H_1=3/8+u^2/2$. Both must equal $2/5$, which gives $u^2=1/20$. At either sign of $u$, the overlaps at distances 2 and 3 are $3/10$ and $1/10$. These two profiles attain the bound.

## Signed lags and reflection

Put $s_i=2a_i-1$, $i'=N-1-i$, $e_i=(s_i+s_{i'})/2$ and $y_i=(s_i-s_{i'})/2$ for $i<n$. Write $E=(e_0,\dots,e_{n-1},e_{n-1},\dots,e_0)$ and $Y=(y_0,\dots,y_{n-1},-y_{n-1},\dots,-y_0)$. Then $\sum_{i<n}e_i=0$ and $|y_i|\le1$. Define $C_d(v)=\sum_{i=0}^{N-1-d} v_i v_{i+d}$. Reflection exchanges the two mixed products in $C_d(E+Y)$ and reverses their sign. Thus $C_d(s)=C_d(E)+C_d(Y)$. Expanding both signed overlaps shows their maximum, multiplied by $4n$, is

$$N-d-C_d(E)-C_d(Y)+2\left|\sum_{i<d}y_i\right|\qquad(1\le d\le n).$$

## Six cells

On p. 97, equation (6), of their 1966 article, Moser and Murdeshwar give a three-height profile on six equal cells. At mean $1/2$, its outer heights are $(1-1/\sqrt3)/2$, the next ones are $1/2$, and the two central heights are $(1+1/\sqrt3)/2$. Their peak $7/36$ on an interval of length one becomes $7/18$ on the interval of length two used here. The lower bound below proves that this earlier construction attains the unrestricted six-cell optimum and fixes all equality cases. [Moser and Murdeshwar, p. 97](https://www.impan.pl/shop/publication/transaction/download/product/96299) · [Haugland's six-cell data](https://www.neutreeko.net/mop/006.htm)

Take the weighted average of the worse signed overlaps at distances 1 and 2, with weights $2/3,1/3$. Write $(u,v,z)=(y_0,y_1,y_2)$. Multiplying this average by 36 and subtracting 14 gives

$$4e_1^2+4(|u|-uv)+2(|u+v|-z(u+v))+2z^2\ge0.$$

This proves the lower bound. Equality forces $e_1=u=v=z=0$. The remaining even signs are $(b,0,-b,-b,0,b)$. Since both weights are positive, both lag peaks must agree. This gives $5-b^2=4+2b^2$, so $b=\pm1/\sqrt3$. Substitution gives $12H(d)$ equal to $14/3$ for $|d|=0,1,2$. Its remaining values at $|d|=3,4,5$ are $11/3,2,2/3$, respectively. Hence both words attain the bound.

## Eight cells

Use weights $w_1=A/D$, $w_2=t-2w_1$, $w_3=1+w_1-t$, where

$$D=60698t^2-155868t+102114,\qquad
A=6479t^3-29233t^2+31434t-6138.$$

They are positive and sum to one. The weighted average of the constant terms $8-d$ at distances $1,2,3$ is $5+t$. We show that the remaining even and odd contributions are nonnegative.

For the even part use the first three $e_i$ as coordinates. Balance gives $e_3=-e_0-e_1-e_2$. In these coordinates let $G$ represent $-2D\sum_{d=1}^3 w_d C_d(E)$. Its first two leading principal minors are positive, and its determinant vanishes. The checker proves these signs and identities in the isolated quartic root. Thus $G$ is positive semidefinite of rank two. Let $k$ be the cross product of its first two rows, completed to eight entries by balance and reflection, and put $q_d=-C_d(k)$, $R=q_2-q_1$. The checker establishes $R>0$ and $k_i^2\le R$. For the signs $s_i=k_i/\sqrt R$ it checks

$$ (5+t-8+d)R-q_d\ge0\qquad(0\le d\le7),$$

with equality exactly at $d=1,2,3$. This gives the upper word with heights $(1+s_i)/2$, or its complement.

For the odd part put $L(y)=2\sum_{d=1}^3 w_d|\sum_{i<d} y_i|$, $Q(y)=-\sum_{d=1}^3 w_d C_d(Y)$. The checker proves $L(z)+Q(z)>0$ on $\|z\|_\infty=1$. A simultaneous sign reversal leaves the expression unchanged, so it suffices to cover the four faces with one coordinate equal to $+1$. The proof uses the rational bounds $1000w_1\in(367,368)$, $1000w_2\in(425,426)$, and $1000w_3\in(206,207)$. It bisects closed boxes and bounds each product and each absolute value using their interval endpoints. Strict positivity is certified on all 1,083 final boxes. For $y=rz$, $0<r\le1$,

$$L(y)+Q(y)=r^2(L(z)+Q(z))+r(1-r)L(z)>0.$$

At $y=0$ the expression vanishes. Combining the even and odd bounds proves the global lower bound. Any minimizer must have $y=0$ and even coordinates in the kernel of $G$. Both distance-1 and distance-2 overlaps equal the peak, since their weights are positive. Equating them forces the multiplier of $k$ to be $\pm1/\sqrt R$. This proves the stated uniqueness up to complementation.

Run `python -B verify_eight.py` for the exact algebra, attaining word, and integer box cover. The script uses only the Python standard library. [Verifier](verify_eight.py)

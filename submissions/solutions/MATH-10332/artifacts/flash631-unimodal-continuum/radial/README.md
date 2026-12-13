# Center-monotone profiles have strictly larger minimum overlap

Every balanced profile on $[-1,1]$ that is reflection-symmetric and monotone as a function of distance from the center has peak overlap at least **$0.381663$**. An exact replay of Haugland's reflection-symmetric 51-cell profile gives a peak below **$0.380926853433086975$**. Thus restricting reflection-symmetric profiles to be monotone in distance from the center strictly increases the infimum. The conclusion holds for either direction of monotonicity, since replacing $f$ by $1-f$ preserves the peak. [Haugland's original construction](https://arxiv.org/html/1609.08000) · [Exact lower certificate](n48.json) · [Upper checks](upper.py)

For the monotone class itself, an explicit rational profile gives an upper endpoint of `0.381990998347979759`. The checked monotone bracket has width below `0.000327999`. The unrestricted continuum and unrestricted symmetric infima are separate from this bracket.

## The radius law

Take $0\le f\le1$ on $[-1,1]$ with mass one, and extend $f$ and its complement separately by zero. Use

$$H_f(t)=\int_{\mathbb R}f(x)\bigl(\mathbf1_{[-1,1]}(x+t)-f(x+t)\bigr)\,dx,
\qquad M(f)=\sup_t H_f(t).$$

For a symmetric profile nonincreasing in $|x|$, the layer-cake representation expresses $f$ almost everywhere as a mixture of the indicators of $[-r,r]$ for $r\in[0,1]$. Indeed, each positive superlevel set is a centered interval up to endpoints. The normalized layer variable gives a probability law for its radius $R$, including any mass at $0$ or $1$. Conversely, every such law gives $f(x)=\Pr(R\ge|x|)$ almost everywhere. Fubini's theorem gives $\int f=2\mathbb ER$, so balance is exactly $\mathbb ER=1/2$.

For $t\ge0$, the intersection of one centered interval of radius $r$ with the translate of one of radius $s$ has length

$$K_t(r,s)=(r+s-t)_+-(r-s-t)_+-(s-r-t)_+.$$

Here $v_+=\max(v,0)$. With $R,S$ independent draws from the radius law,

$$H_f(t)=\mathbb E K_t(R,1)-\mathbb E K_t(R,S).$$

This formula uses the entire interval $[-1,1]$ for the first term and the two independent layer intervals for the second. Reflection makes $H_f$ even, and shifts of magnitude at least two give zero.

## A one-sided discretization with a weighted error

Fix $N$ and shifts $t=k/N$, $0\le k\le2N$. Independently round $R$ and $S$ at random to their neighboring grid points, with probabilities that preserve each conditional mean. Their rounded law $p=(p_0,\ldots,p_N)$ is a probability distribution with $\sum_i(i/N)p_i=1/2$. Let $\widehat H$ be the overlap of its profile. For nonnegative weights $w_k$ that sum to one,

$$\sum_k w_k H_f(k/N)\ge\sum_k w_k\widehat H(k/N)-\frac{\max(2w_0,w_1,\ldots,w_{2N})}{4N}.\tag{1}$$

To see this, the term $K_{k/N}(r,1)$ is affine on each grid cell, so rounding preserves its expectation. The sum hinge $(r+s-k/N)_+$ can only increase under rounding. Its coefficient in $H_f$ is negative, so it contributes in the favorable direction in (1). For the difference hinges write $r=(i+x)/N$, $s=(j+y)/N$ with $0\le x,y\le1$. The first difference hinge can have a nonzero interpolation defect only when $i-j=k$. In that case its defect, multiplied by $N$, is

$$x(1-y)-(x-y)_+=\min(x,y)(1-\max(x,y))\le 1/4.$$

The other hinge follows by exchanging $r,s$. For each fixed pair of cells, both hinges can contribute at the same time only when $k=0$ and $i=j$. Otherwise at most one positive shift contributes. This gives (1) pointwise for the interpolation error and hence for every radius law. In particular, when the weights are distributed so that the largest weight is $O(1/N)$, the transfer error is $O(1/N^2)$.

## Exact finite certificate

Write $B_k(i,j)=\frac12[K_{k/N}(i/N,1)+K_{k/N}(j/N,1)]-K_{k/N}(i/N,j/N)$, so that $\widehat H(k/N)=p^{\mathsf T}B_kp$. The verifier checks nonnegative lag weights $w_k$, nonnegative coefficients $\rho_{ij}$, and a nonnegative scalar $\epsilon$. For the claimed continuum lower bound $L$, put $L_g=L+\max(2w_0,w_1,\ldots)/(4N)$. The quadratic form

$$p^{\mathsf T}\Bigl(\sum_k w_k B_k\Bigr)p
-L_g\Bigl(\sum_i p_i\Bigr)^2
-\sum_{i\le j}\rho_{ij}p_i p_j
-\epsilon\Bigl[\Bigl(\sum_i p_i\Bigr)^2-\sum_i p_i^2\Bigr]$$

is positive definite after restricting to the mean-zero subspace $\sum_i(i/N-1/2)p_i=0$. The terms subtracted after the $L_g$ term are nonnegative on the probability simplex. Every grid law of mean $1/2$ therefore has weighted peak at least $L_g$. Inequality (1) proves $M(f)\ge L$ on the full continuum class.

The checker reconstructs $B_k$ from integer hinge evaluations, normalizes integer lag weights, and eliminates $p_0$ using the mean equation. It clears denominators and certifies strictly positive leading principal minors by fraction-free integer elimination. The $N=48$ proof checks 48 positive minors, with an exact rounding penalty of $45899667859/192000000261120$ (about `0.000239061`).

The numerical proposal uses a positive semidefinite matrix with entrywise nonnegative entries in place of $p p^{\mathsf T}$. It retains the linear consequences of probability and mean balance. Extra nonnegative variables represent the maximum-lag-weight transfer penalty in the dual. Rationalization uses positive padding as displayed in the form. The proof uses only the rational coefficients, with no assumption that the numerical program finds the exact grid minimum.

## Upper witnesses and distance from monotonicity

The printed decimals of Haugland's 51-cell profile sum to exact mass one. Direct rational pair products at all 101 signed grid lags give the peak

$$64757565083624785688821235069923/170000000000000000000000000000000,$$

at lags $-2$ and $2$ in cell units. Between adjacent grid shifts, contributions interpolate linearly, so this is the continuous peak. The witness has inward decreases in height and is symmetric. The comparison uses Haugland's 2016 construction. His 1996 paper supplies the earlier 21-step historical benchmark, without a monotone-class optimality assertion in the sources checked here. White's later continuum work concerns the unrestricted lower-bound problem. [Haugland 1996](https://doi.org/10.1006/jnth.1996.0064) · [Haugland 2016](https://arxiv.org/abs/1609.08000) · [White](https://arxiv.org/abs/2201.05704)

The rational monotone upper uses the law in [radial501.json](radial501.json). Its nonzero radius atoms are odd multiples of $1/501$, so its profile is constant on 501 equal cells. The atom at radius zero affects only the value at the center. The verifier checks the exact probability mass and mean, builds the symmetric monotone word from its cell midpoints, and counts all 1,003 signed grid overlaps including zero and the two shifts of magnitude two. The exact peak is $4803594141074697499461643497529/12575150100000000000000000000000$, attained at signed cell lags $-44$ and $44$.

For any two balanced profiles, $|M(f)-M(g)|\le\|f-g\|_1$. To prove this, write $u=f-g$. The difference of the overlaps at each shift is the sum of two integrals, each pairing $u$ or a translate of $u$ with a function between zero and one, with one minus sign. Since $\int u=0$, each integral has absolute value at most $\|u\|_1/2$. This shows that every balanced profile with peak at or below Haugland's symmetric upper is at $L^1$ distance at least `0.000736146566913025` from every balanced radial-monotone profile. The strict gap between the infima therefore does not depend on whether the symmetric infimum is attained.

## Replay

Run from this directory. The exact replay uses only the Python standard library.

```bash
python -S -B verify.py n48.json
python -S -B upper.py radial501.json
python -S -B controls.py
```

The controls compare the radius formula with direct geometric integration at signed shifts, exercise the rounding estimate on rational pairs, and reject two altered certificates. The replay uses the frozen rational inputs and runs without a numerical solver. [Exact saved replay](../verification.json) · [File hashes](../receipt.json)

# A bounded fluctuation window for the largest repeated clade

Let $X_n$ be the largest leaf count of two distinct clades with the same branching shape in one critical beta-splitting tree on $n$ leaves. There is a computable integer $c_n$ for which $X_n-c_n$ is bounded in every fixed $L^p$, $1\le p<\infty$. For all sufficiently large hosts the following inclusive windows each have at least the indicated probability. Child order is retained or forgotten consistently throughout the tree.

| Child convention | At least 95% | At least 99% | Upper limit on total variation to the phase-dependent discrete Gumbel law |
|---|---:|---:|---:|
| Ordered | $[c_n-1,c_n+3]$ | $[c_n-2,c_n+4]$ | 0.0018828 |
| Unordered | $[c_n-2,c_n+4]$ | $[c_n-3,c_n+6]$ | 0.0035934 |

The center is the last threshold $m$ for which $n^2 A_m\ge1$, where $A_m$ is the limiting expected count of threshold-minimal matching pairs per $n^2$. Each $A_m$ requires only child-shape probabilities at sizes below $m$. The previous first-order law gave logarithmic growth and subpolynomial fluctuations about the leading expression. The bounds below give a window of constant width about this occupation-based center, with a positive lower bound on the variance as well. They apply to the random-tree model. [Original question, §4.6](https://arxiv.org/html/2303.02529v3#S4.SS6) · [Primary logarithmic bounds](https://arxiv.org/html/2609.24973v1#S3) · [Earlier fluctuation estimate](./maximum-law.md) · [Finite computation of $A_m$, equation (2)](./occupation-poisson.md)

## Adjacent shape-collision probabilities

Write $S_j=\sum_T p_j(T)^2$ and $S_{j,4}=\sum_T p_j(T)^4$ for the powers of the independent $j$-leaf shape law. Define $u_j=S_j/j^2$, $R_j=u_{j+1}/u_j$, $U_n=\sum_{i+k=n}u_i u_k$ over positive ordered split sizes, and $H_m=\sum_{i=1}^m1/i$. The following inequalities hold for **every** $j\ge1024$, with the indicated rational constants.

$$
r\ \le\ R_j\ \le\ t(1-2/j).
\tag{1}
$$

| Child convention | $r$ | $t$ | Existing bracket for $\rho=\lim S_j^{1/j}$ |
|---|---:|---:|---:|
| Ordered | 0.27444 | 0.27500 | [0.27467, 0.27470] |
| Unordered | 0.43138 | 0.43225 | [0.43175, 0.43176] |

The limit of the roots supplies the last column. It does not by itself bound consecutive coefficients. We use the exact root-split recurrence and the earlier weighted shift of its convolution. For ordered children put $\gamma=1$ and $e_n=0$. For unordered children put $\gamma=2$, $e_{2k+1}=0$ and $e_{2k}=S_{k,4}/(2k^4U_{2k})$. With split probabilities $u_i u_k/U_n$ and $g_n=(1-1/n)^{-1}(1+1/(nH_{n-1}))^{-2}$, the identities are
$$
u_n=\frac{\gamma(1-e_n)U_n}{4H_{n-1}^2},
\qquad R_n=g_n\frac{1-e_{n+1}}{1-e_n}\,
   \mathbb E\frac{iR_i+kR_k}{n}.
\tag{2}
$$
The correction accounts for pairs of identical children at an equal split. The earlier analysis obtained positivity of the lower envelope from (2). [Weighted split identity, equation (6)](./sibling-expansion.md) · [Ordered and unordered rate enclosures](./proof.md) · [Independent collision recurrence](https://github.com/Okidoki9903/unsolved-science/pull/2311)

### The finite certificate

Put $M=1024$, $N=2048$, $w_i=u_i/r^i$ and $d_i(z)=i(1-R_i/z)$. The following two sums measure the effect of small child sizes on the induction.
$$
 C_-=\frac{\gamma}{2}\sum_{i<M}w_i[d_i(r)]_+,\qquad
 C_+=\frac{\gamma}{2}\sum_{i<M}w_i[2-d_i(t)]_+ .
$$
The positive-part operation is $[x]_+=\max(x,0)$. For $M\le i<N$ the table encloses the minimum of $R_i$ from below and the maximum of $iR_i/(i-2)$ from above. The last two columns are upper bounds.

| Children | Minimum ratio ≥ | Maximum adjusted ratio ≤ | $w_M$ ≥ | $C_-/H_{N-1}^2$ ≤ | $C_+/H_{N-1}^2$ ≤ |
|---|---:|---:|---:|---:|---:|
| Ordered | 0.2744508511 | 0.2749879371 | 0.0731325766 | 0.55709996 | 0.98649377 |
| Unordered | 0.4313886601 | 0.4322328650 | 0.0358345406 | 0.56249425 | 0.98504799 |

The first calculation uses an outward integer grid for $w_i$. On the unordered diagonal it computes the exact fourth power through child size 64, then bounds it by $S_{k,4}\le M_k^2S_k$, with $M_k=\max_T p_k(T)<9k(0.49)^k$. The second calculation uses directed decimals at the raw scale $S_{j,p}/j^p$ for every needed dyadic order, including the fourth powers at all required sizes. It sums oriented splits and separates equal and unequal child shapes on the diagonal. The independent prefix calculation uses no maximum-atom estimate. Both methods enclose the same finite inequalities. [Certified unordered maximum-atom bound](https://github.com/RickyDash/unsolved-science/blob/edbce270638270c83abc921a633d77ca8c87e9a2/submissions/solutions/ARXB-30006/artifacts/rickydash-most-likely-unordered/proof.md) · [Numerical certificate](./adjacent-ratios.json)

### Propagation to every size

Suppose (1) holds from $M$ through $n-1$ for $n\ge N$. For $i<M$, successive lower ratio bounds give $u_{n-i}/u_n\le r^{-i}$ since $n-i\ge M$. By (2), the probability of this particular **oriented** child size is at most $\gamma w_i/(4H_{n-1}^2)$. For $i\ge M$ the two inductive inequalities give $d_i(r)\le0$ and $d_i(t)\ge2$. Charging the positive deficits from both orientations now gives
$$
 \mathbb E[d_i(r)+d_k(r)]\le C_-/H_{n-1}^2<3/5,\qquad
 \mathbb E[d_i(t)+d_k(t)]\ge 4-C_+/H_{n-1}^2>3.
 \tag{3}
$$

In the unordered case $U_{2k}\ge u_k^2$, so $e_{2k}\le M_k^2/(2S_k)$. For $M\le k\le n$, the induction also gives $w_k\ge w_M\ge1/100$. Therefore for the even arguments among $n,n+1$,
$$
 e_{2k}\le4050\,((0.49)^2/r)^k\le4050(3/5)^k .
$$
Both $e_n,e_{n+1}$ are at most $1/(100n^2)$. The certificate checks $4050(3/5)^M\,100(2M+1)^2<1$, and the ratio of successive left sides in $M$ is bounded above by $(3/5)((2M+3)/(2M+1))^2<1$. This estimate uses only smaller ratio indices than the one being proved.

Write $x=1/n$, $H=H_{n-1}\ge H_{N-1}>8$. Substituting the first bound of (3) into (2) gives
$$
 \frac{R_n}{r}\ge\frac{(1-x/4)(1-e_{n+1})(1-3x/5)}{1-x}\ge1 .
$$
Here $(1+x/H)^{-2}\ge1-2x/H$, and the numerator is at least $1-x/4-e_{n+1}-3x/5\ge1-x$. For the upper estimate, (2) and (3) give
$$
 \frac{R_n}{t}\le\frac{1-3x}{(1-x)(1-e_n)}\le1-2x.
$$
Indeed $(1-2x)(1-x)=1-3x+2x^2\le1$, and multiplying it by $1-e_n$ costs at most $x^2/100$. This closes both inequalities by strong induction. Lean 4.36 checks charging a finite prefix and the two scalar inequalities over the rationals. The split-law and probability arguments are written proofs. [Formal checks](./AdjacentRatios.lean)

## Consequences for the maximum

The limiting mark weights satisfy $V_j=A_j-A_{j+1}\sim H_{j-1}^2u_j/[2\zeta(2)^2(j-1)^2]$. Hence $V_{j+1}/V_j=R_j(1+o(1))$. Summing the eventual upper and lower inequalities over the positive tail gives
$$
r\le\liminf_j A_{j+1}/A_j\le\rho\le\limsup_j A_{j+1}/A_j\le t .
\tag{4}
$$
The two middle inequalities follow by multiplying successive ratios and using $A_j^{1/j}\to\rho$. In particular the earlier lower-envelope formula for either of the two all-pair Poisson approximations now has numerical bounds. For $0<z<1$ write $g(z)=y e^{-y}$, $y=\log(1/z)/(1-z)$. The lower limit of $(\log\log n)^2$ times their total variation error is in $[\kappa_0g(r),\kappa_0g(\rho_{\rm high})]$, since $g$ is increasing. This gives **[0.1983173062, 0.1983753305] ordered** and **[0.4795702527, 0.4796572706] unordered**, rounded outward. The upper limits remain 0.243271269965 and 0.523426799949 to twelve decimal places. [Earlier error formula, equations (4)–(5)](./sibling-expansion.md)

For all large $n$ the crossing $c=c_n$ lies strictly inside the support, satisfies $c\sim 2\log n/\log(1/\rho)$, and has phase $x_n=n^2A_c$ with $1\le x_n\le1/r+o(1)$. For each fixed $a,b\ge0$ integral, (4) and $n^2 A_{c+1}<1$ imply
$$
 \liminf_n \Pr(c-a\le X_n\le c+b)
       \ge \exp(-t^b)-\exp(-t^{-a}).
 \tag{5}
$$
Indeed the approximating strict CDF at $c+b+1$ is at least $\exp(-t^b)+o(1)$ and that at $c-a$ is at most $\exp(-t^{-a})+o(1)$. The true distribution has total variation distance $O(n^{-7/10})$ from this occupation law. The four lower bounds for the windows at the top are respectively 0.95306990 and 0.99429537 ordered, 0.96095523 and 0.99349459 unordered. The strict margins over 95% and 99% give the eventual guarantees. [Occupation approximation](./occupation-poisson.md)

For moment bounds take any fixed $t'\in(t,1)$ and start at a fixed index beyond which every tail ratio is at most $t'$. Above that index the centered occupation law has a geometric right tail and a left tail bounded by $\exp(-(t')^{-a})$ at offset $-a$. Below the fixed index the entire left mass is at most $\exp(-n^2 A_{j_0})$ and the distance to the center is $O(\log n)$. Capping the maximum above at $\lfloor n/2\rfloor$ only decreases the right tail. Thus its centered moments of every fixed order are uniformly bounded. Couple this law to $X_n$ with failure probability $O(n^{-7/10})$. Both variables have $L^{2p}$ norm $O(\log n)$, for $X_n$ by the earlier first-order moment bound. Cauchy–Schwarz on the failure event makes their $L^p$ distance $o(1)$. Also the largest atom has upper limit at most $(1-r)r^{r/(1-r)}<1$, by maximizing $e^{-rz}-e^{-z}$ over $z\ge0$ in the tight window and then sending its width to infinity. For an independent copy $X'_n$, $2\operatorname{Var} X_n=\mathbb E(X_n-X'_n)^2\ge1-\sup_j\Pr(X_n=j)$. This gives a strictly positive lower limit for the variance. [Earlier moment bound, equation (4)](./maximum-law.md)

## How close is a discrete Gumbel distribution?

For any fixed $q$ in the tabulated bracket for $\rho$, including its rational midpoint, define the integer-valued $Y_n$ by the strict CDF
$$
 \Pr(Y_n<h)=\exp(-x_n q^h),\qquad h\in\mathbb Z .
$$
This is a discrete Gumbel law with host-dependent phase. Let $\delta=\max(\rho_{\rm high}/r,t/\rho_{\rm low})-1$. On each fixed offset $h$, the logarithms of $n^2 A_{c+h}$ and $x_n q^h$ differ by at most $|h|\delta+o(1)$ from (4) and $\log v\le v-1$. The derivative magnitude of $e^{-y}$ in $\log y$ is $F(y)=ye^{-y}$. At a positive offset $h$, every intervening $y$ is at most $t^h/r+o(1)$. At a negative offset $-h$, every such $y$ is at least $t^{-h}+o(1)$. The limiting upper bounds for the corresponding absolute CDF differences are
$$
 d_h^+=h\delta\min(3/8,t^h/r),\qquad
 d_h^-=h\delta\min(3/8,(11/20)t^h),\qquad h\ge1.
$$
Here $\sup_y F(y)=1/e<3/8$ and $\sup_y yF(y)=4/e^2<11/20$. Offset zero contributes zero in the limit. Both sequences of laws are tight uniformly at large $n$. On a finite interval each absolute atom difference is bounded by the sum of its two neighboring absolute CDF differences. Divide by two, include the outside tail probabilities, take the upper limit in $n$ and then widen the interval. It follows that
$$
\limsup_n d_{\rm TV}(\mathcal L(X_n-c),\mathcal L(Y_n))
 \le\sum_{h\ge1}(d_h^++d_h^-).
$$
The upper limit of the maximum absolute CDF difference is bounded by $\sup_{h\ge1}\max(d_h^+,d_h^-)$. Summing geometric tails gives the total variation bounds at the top and CDF bounds **0.0006622 ordered** and **0.0008686 unordered**. The theorem allows a positive approximation error. Convergence of all consecutive ratios, an exact Gumbel limit along each phase and a closed elementary center remain open.

## Finite checks and reproduction

At 100 leaves the midpoint-base Gumbel law has total variation distance **[0.1237794759, 0.1237794760]** ordered and **[0.1668041379, 0.1668041380]** unordered from the true distribution. The certificate includes the crossing and phase at 32, 64 and 100 leaves for both conventions. Small hosts can have errors much larger than the upper limits. The proof gives no finite onset for the asymptotic coverage or Gumbel bounds. [Finite model laws](./finite-maximum.md) · [All six comparisons](./adjacent-ratios.json)

Run from this directory using the Python 3 standard library. The independent calculation checks 2,048 prefix ratios, 6,143 raw power coefficients, 27 directly enumerated small-tree moments and six full finite distributions. It recomputes the finite distributions by prime-encoded inclusion–exclusion and evaluates total variation by summing positive mass differences. The model-level probability results await human review. [Primary calculation](./adjacent_ratios.py) · [Independent calculation](./verify_adjacent_ratios.py) · [Verification counts](./adjacent-ratio-verification.json)

~~~sh
python adjacent_ratios.py > replay-ratios.json
cmp replay-ratios.json adjacent-ratios.json
python verify_adjacent_ratios.py > replay-ratio-check.json
cmp replay-ratio-check.json adjacent-ratio-verification.json
lean -o AdjacentRatios.olean AdjacentRatios.lean
LEAN_PATH=. leanchecker AdjacentRatios
~~~

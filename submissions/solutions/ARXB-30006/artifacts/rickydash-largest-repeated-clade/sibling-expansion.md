# The leading error constants for repeated-clade Poisson maxima

For the two earlier all-pair Poisson approximations to the largest repeated shape in a critical beta-splitting tree, the exact upper limit of $(\log\log n)^2$ times the total variation error is **0.243271269965** for ordered children and **0.523426799949** for unordered children, rounded to 12 decimal places. The normalized error stays bounded away from zero and oscillates with host size. Its host-specific first-order term can be evaluated from the limiting clade occupations. The preceding analysis determined the order of the upper limit and a lower bound on a subsequence. [Earlier nested-pair estimate](./nested-pairs.md) · [Coefficient enclosures](./sibling-expansion.json)

A correction based on the smaller sibling removes the leading error. Each further term gives an additional inverse power of $\log n$ in the asymptotic error. The claims concern the largest leaf count $R_n$ for which two distinct clades in one tree have the same branching shape. [Survey, Open Problem 7(ii)](https://arxiv.org/html/2303.02529v3#S4.SS6) · [Primary logarithmic bounds](https://arxiv.org/html/2609.24973v1#S3) · [Related Poisson approximations in conditioned Bienaymé trees](https://arxiv.org/abs/2607.22291)

## Sibling-size expansion

Let $S_j=\sum_t p_j(t)^2$ be the independent shape collision probability under the chosen convention, $S_{j,4}=\sum_t p_j(t)^4$, $\rho=\lim_j S_j^{1/j}\in(0,1)$ and $L=\log(1/\rho)$. Write $H_u=\sum_{i=1}^u1/i$, $\phi_j=H_{j-1}/[\zeta(2)j(j-1)]$, $B_j=\phi_j^2 S_j/2$ for $j\ge2$. If $C_{j,i}$ denotes the unconditional collision power for a parent with child sizes $j\ge i$, set
$$
 D_j=\tfrac12\sum_{i\le j}\phi_{j+i}^2 C_{j,i},\qquad
 V_j=B_j-D_j=A_j-A_{j+1}.
$$
Here $A_j$ is the limiting occupation weight for threshold-minimal matching pairs. Nonnegativity follows from the pathwise injection at adjacent thresholds, or by taking the limit of the finite parent subtraction. The maximum of independent Poisson marks of rates $n^2 V_j$ has strict CDF $e^{-n^2 A_m}$ for $2\le m\le h=\max(1,\lfloor n/2\rfloor)$, with default one and support capped at $h$. For $n\ge2$ this law is within $O(n^{-7/10})$ in total variation of the true maximum. [Limiting occupation construction and proof](./occupation-poisson.md) · [Finite parent identity](./nested-pairs.md) · [Tagged-leaf occupation law](https://doi.org/10.1214/24-ECP645)

Set $c=1/2$ ordered or $c=1$ unordered. For $i<j$ the parent power is $4c\,q_{j+i}(i)^2S_iS_j$, where $q_s(i)=s/[2H_{s-1}i(s-i)]$. Cancelling the two split factors against $\phi_{j+i}^2$ gives
$$
 H_{j-1}^2\frac{D_j}{B_j}
 = c\sum_{i<j}\frac{S_i}{i^2}\left(1+\frac{i}{j-1}\right)^{-2}
 +\frac{(j-1)^2\,T_j}{4j^2(2j-1)^2}, \tag{1}
$$
where $T_j=S_j$ ordered and $T_j=2S_j-S_{j,4}/S_j$ unordered. The final term comes from the equal split, whose two orientations coincide. Both it and the cost of extending the first sum to $i=\infty$ are exponentially small in $j$, by the collision root limit. In particular, for each fixed $r\ge0$,
$$
 \kappa_r=c\sum_{i\ge1}i^{r-2}S_i
$$
is finite and positive. Taylor's theorem on $x\ge0$ for $(1+x)^{-2}$ gives, for each fixed $K\ge0$,
$$
 H_{j-1}^2 D_j/B_j
 =\sum_{r=0}^{K}(-1)^r(r+1)\kappa_r (j-1)^{-r}
       +O_K\!\left((j-1)^{-K-1}\right). \tag{2}
$$
Indeed the absolute Taylor remainder is at most $(K+2)x^{K+1}$, and the next sibling moment is finite.

For $K$ terms, use all indices $0\le r<K$ in (2), divide the sum by $H_{j-1}^2$, and clip the resulting fraction to $[0,1]$. Denote it by $f_{j,K}$ and let $Q_{n,K}$ be the maximum of Poisson marks with rates $n^2 B_j(1-f_{j,K})$, using the same cap and default. For $K=0$ the fraction vanishes. For any fixed positive $K$, clipping is inactive for all large $j$ by positivity of $\kappa_0$. Equation (2) gives
$$
 \frac{B_j(1-f_{j,K})}{V_j}-1
 =\frac{(-1)^K(K+1)\kappa_K}{(j-1)^K H_{j-1}^2}(1+o(1)).
 \tag{3}
$$

## A formula at each host size

Define $b_n=2\log n/L$, $\epsilon_n=(K+1)\kappa_K/[b_n^K(\log b_n)^2]$, $F(x)=xe^{-x}$, and
$$
 G_n=\max_{2\le m\le h}F(n^2 A_m).
$$
If $P_n=\mathcal L(R_n)$, then
$$
 d_{\rm TV}(P_n,Q_{n,K})=\epsilon_n\,[G_n+o(1)]. \tag{4}
$$
Only two thresholds are needed to evaluate $G_n$ for all sufficiently large $n$. Use the adjacent indices for which $n^2 A_m\ge1\ge n^2 A_{m+1}$. This works because $F$ increases up to one and decreases thereafter.

To prove (4), compare $Q_{n,K}$ to the maximum with rates $(1+(-1)^K\epsilon_n)n^2 V_j$, which are positive for large $n$. Fix $0<s<1/3$, put $a=\lfloor(1-s)b_n\rfloor$ and $B=\lceil(1+s)b_n\rceil$. On $a\le j\le B$, the rates of these two processes differ by at most $(O_K(s)+o_s(1))\epsilon_n$ times their common minimum, from (3). Couple each pair of rates using their independent common and residual Poisson components. If the common rate at $j$ is $v_j$ and its tail is $u_j=\sum_{k\ge j}v_k$, the chance that a residual mark at $j$ exceeds the common maximum is at most the differing rate times $e^{-u_j}$. Since
$$
 \sum_{j=a}^{B} v_j e^{-u_j}\le\sum_{j=a}^{B}(e^{-u_{j+1}}-e^{-u_j})\le1,
$$
the band costs at most $(O_K(s)+o_s(1))\epsilon_n$. The chance that the common maximum falls below $a$ is at most $\exp(-n^{2s+o(1)})$, since the single size-$a$ common rate is asymptotic to $n^2 B_a$ there. The total rate above $B$ in the two processes is $O(n^2\sum_{j>B}B_j)=n^{-2s+o(1)}$. These estimates use $S_j=\exp(-Lj+o(j))$. Taking the limsup divided by $\epsilon_n$ first and then sending $s$ to zero proves a coupling error $o(\epsilon_n)$.

For the common scale multiplier $1+\delta$, the magnitude of the strict-CDF difference is $|e^{-x}-e^{-(1+\delta)x}|$ at $x=n^2 A_m$. As a function of $x\ge0$ this is unimodal for $\delta>-1$, $\delta\ne0$. The finite sequence of absolute differences across the thresholds is therefore unimodal and has zero at both support endpoints. Its sign before taking magnitudes is constant. Summing the absolute successive differences and dividing by two proves that total variation is **exactly** the largest CDF difference for this comparison. Taylor's theorem, using the boundedness of $x^2e^{-x/2}$ for $|\delta|\le1/2$, gives the uniform estimate $|e^{-x}-e^{-(1+\delta)x}|=|\delta|F(x)+O(\delta^2)$. Apply this at $\delta=(-1)^K\epsilon_n$ and use the $O(n^{-7/10})$ true-law comparison. This proves (4).

For $K=0$, the result also applies to the two published approximations using the squared finite mean or exact finite factorial pair count at each size. The difference of either of their size-$j$ rates from $n^2 B_j$ is $O(n S_j)$ uniformly in $j$, by the uniform mean-residual and variance bounds. On and above $a$ these differences sum to $n^{-1+2s+o(1)}$. The chance of no common mark at or above $a$ is superpolynomially small because the single rates there are asymptotic to $n^2B_a$ and the relative difference is $O(1/(n\phi_a^2))$. Unequal defaults and marks outside the support cap consequently cost $o(\epsilon_n)$ as well: marks above $h$ have exponentially small total intensity. [Finite-rate comparison](./occupation-poisson.md) · [Earlier Poisson maxima](./maximum-law.md)

## Oscillation and the positive lower envelope

Since $V_m\sim B_m>0$ and $B_m^{1/m}\to\rho$, the tail $A_m=\sum_{j\ge m} V_j$ has $A_m^{1/m}\to\rho$. Thus $n=\lceil A_m^{-1/2}\rceil$ eventually has $m\le h$ and $n^2 A_m\to1$. Together with $F(x)\le 1/e$ this gives $\limsup_n G_n=1/e$.

Write $r_*=\liminf_m A_{m+1}/A_m$. For $0<r<1$ define $g(r)=F(\log(1/r)/(1-r))$, with the continuous extensions $g(0)=0$ and $g(1)=1/e$. When two consecutive tail weights have ratio $r$ and straddle one after scaling, write the larger scaled weight as $z\in[1,1/r]$. The factor is $\max(F(z),F(rz))$. Its minimum is $g(r)$, where $F(z)=F(rz)$. The function $g$ is increasing because $\log(1/r)/(1-r)$ decreases from infinity to one. The crossing index tends to infinity with $n$, yielding $\liminf_n G_n\ge g(r_*)$. Conversely for any sequence of indices tending to $r_*$, take the nearest integer to $\sqrt{\log(1/r)/[(1-r)A_m]}$, with $r=A_{m+1}/A_m$. The rounding perturbs the log scale by $o(1)$. All the functions $F(n^2A_j)$ change uniformly by $o(1)$ since $xF'(x)$ is bounded, even if the crossing index changes. The support cap eventually exceeds $m+1$. This proves
$$
 \liminf_n G_n=g(r_*), \qquad \limsup_n G_n=1/e. \tag{5}
$$

Here $0<r_*\le\rho<1$, so the two limits in (5) are strictly different and the lower one is positive. The upper bound $r_*\le\rho$ follows by multiplying successive tail ratios and using the root limit. For positivity we establish a lower bound on consecutive collision ratios. Put $u_j=S_j/j^2$, $R_j=u_{j+1}/u_j$ and $U_n=\sum_{i+k=n}u_i u_k$, where the split indices are positive and oriented. The collision recursion reads
$$
 u_n=\frac{\gamma}{4H_{n-1}^2}(1-e_n)U_n,\quad n\ge2,
$$
with $\gamma=1,e_n=0$ ordered and $\gamma=2$ unordered. In the unordered case $e_n=0$ for odd $n$. For $n=2k$ it equals $S_{k,4}/(2k^4U_{2k})\le S_{k,4}/(2S_k^2)\le p_{\max,k}^2/(2S_k)$. The maximum-atom rate squared is strictly below $\rho$ in this convention, so this defect decays exponentially. [Equal-split recursion](./nested-pairs.md) · [Maximum-atom and collision gap](./terminal-poisson.md)

Reindexing the terms of $U_{n+1}$ from the splits of $n$, each target split receives the two weights $(i-1)+(k-1)=n-1$ when $i+k=n+1$. Thus, under the probability weights $u_i u_k/U_n$ on $i+k=n$,
$$
 R_n=\frac{n}{n-1}\left(\frac{H_{n-1}}{H_n}\right)^2
      \frac{1-e_{n+1}}{1-e_n}\,
      \mathbb E\left[\frac{iR_i+kR_k}{n}\right]. \tag{6}
$$
The scalar before the defect ratio is $1+(1+o(1))/n$. Exponential decay of the defects makes the full prefactor at least one for all sufficiently large $n$. Hence $R_n\ge\min_{i<n}R_i$ there. The finitely many earlier ratios are strictly positive, giving $\inf_n R_n>0$. For ordered shapes, $H_{n-1}\ge2$ at $n\ge5$ already makes the prefactor exceed one, and the minimum of the first four ratios is exactly $2/9$. Finally $B_j=H_{j-1}^2u_j/[2\zeta(2)^2(j-1)^2]$, with $V_j/B_j\to1$. Therefore $\liminf V_{j+1}/V_j>0$, at least $2/9$ ordered. Summing any eventual lower bound over the tail gives the same lower bound on $r_*$. Lean 4.36 checks the underlying weighted index shift for every finite sequence of natural multiplicities. Clearing a common denominator gives the rational instance in (6). The strict positivity argument uses the collision and atom estimates above. [Weighted split identity](./SiblingExpansion.lean)

Consequently the normalized distance $b_n^K(\log b_n)^2 d_{\rm TV}(P_n,Q_{n,K})$ has positive lower limit $(K+1)\kappa_K\,g(r_*)$ and exact upper limit $(K+1)\kappa_K/e$. For $K=0$, replacing $\log b_n$ by $\log\log n$ leaves both limits unchanged. Determining the exact numerical $r_*$ remains open. A proof of $A_{m+1}/A_m\to\rho$ would determine it.

## Checks at finite sizes

| Child convention | $\kappa_0$ | $\kappa_0/e$ | True TV at 100 leaves, zero terms | True TV at 100 leaves, one term |
|---|---:|---:|---:|---:|
| Ordered | 0.661279873 | 0.243271270 | 0.064543563 | 0.016648789 |
| Unordered | 1.422821559 | 0.523426800 | 0.117118511 | 0.023821329 |

The entries are rounded to the nearest displayed decimal. The finite columns use the limiting-occupation rates defined here and the independently certified finite tree distribution. At this small host the two- and three-term corrections give larger errors than the one-term correction. The monotone improvement in the **asymptotic order** gives no monotonicity guarantee at a specified finite host. The lattice factor $G_n$ at $10^6$ leaves is about 0.331401 ordered and 0.339860 unordered. The number $G_n$ is the factor in (4), and has no stated finite remainder at that host. [24 finite errors and 12 lattice factors](./sibling-expansion.json) · [Earlier exact finite laws](./finite-maximum.md)

The programs enclose $\kappa_0,\ldots,\kappa_3$ with positive split recursions and the universal tail bound $S_i\le4i\,2^{-i}$. The independent verifier uses oriented splits, computes the threshold weights by cancelling the root denominators, recomputes the true finite CDFs with the prime-encoded inclusion–exclusion calculation, and checks the equal-split and adjacent-ratio identities in rational arithmetic. The two calculations use the Python standard library. The optional kernel check uses Lean 4.36.0. [Primary calculation](./sibling_expansion.py) · [Independent verification](./verify_sibling_expansion.py) · [Collision envelope](./finite-tv.md) · [Verification counts](./sibling-verification.json)

~~~sh
python sibling_expansion.py > replay-sibling.json
cmp replay-sibling.json sibling-expansion.json
python verify_sibling_expansion.py replay-sibling.json > replay-sibling-check.json
cmp replay-sibling-check.json sibling-verification.json
lean -o SiblingExpansion.olean SiblingExpansion.lean
LEAN_PATH=. leanchecker SiblingExpansion
~~~

The asymptotic proof uses the written maximum-approximation and atom-rate results above and awaits expert review. The numerical checks certify the stated coefficients and finite examples. A finite onset and a uniform numerical bound for the remainder in (4) remain open.

# Absolute moments of the critically sampled clade count

Draw a represented internal clade size $J$ in a realized critical beta-splitting tree with weights $\sqrt{N_j}\exp(t\log N_j/\log n)$, for a fixed real $t$. Write $\langle\,\cdot\,\rangle_{n,t}$ for expectation over this draw given the tree. Use the intensity $\lambda_j$, residual $Z_j=(N_j-\lambda_j)/\sqrt{\lambda_j}$, normalizer $A=\sqrt n\,(\log n)^{3/2}$, cutoff $m=\lfloor\sqrt{n\log n}\rfloor$ and function $F(t)$ from the joint limit theorem. Although the conditional distribution of $Z_J$ tends to a standard normal $G$, its first absolute moment has a contribution from clades above $m$. [Notation, model and weak limit](./critical-sampling.md)

Put $B_*=\frac{2}{3\sqrt{\zeta(2)}}(1-2^{-3/2})$. For every fixed $q>0$, the following limits hold **in probability over the original tree law**:
$$
 \big\langle |Z_J|^q\big\rangle_{n,t}\ \longrightarrow\
 \begin{cases}
 \mathbb E|G|^q,&0<q<1,\\
 \sqrt{2/\pi}+B_*/F(t),&q=1,\\
 +\infty,&q>1 .
 \end{cases}
$$
At $t=0$ the first absolute moment tends to $2.62631169$ to eight decimal places. The normal first absolute moment is $0.79788456$. On each of the two size ranges below, the **unnormalized** numerator divided by $A$ converges in $L^1$.

## Central sizes

For $j\le m$ the mean and variance estimates in the companion proof give $\mathbb E Z_j^2\le C$, uniformly. Multiply the square-root weight comparison there by $|Z_j|$. For each observation,
$$
 |\sqrt{N_j}-\sqrt{\lambda_j}|\, |Z_j|
 \le (N_j-\lambda_j)^2/\lambda_j .
$$
With $c(y)=\min(1,\max(0,y))$, the map $a\mapsto a\exp(t c(2\log a/L))$ extended by zero at zero is uniformly Lipschitz. The aggregate expected cost of replacing $\sqrt{N_j}$ by $\sqrt{\lambda_j}$ in this tilted weight, holding $Z_j$ fixed, is $O_t(m/A)=O_t(1/L)$. With the resulting deterministic weights, replacing $|Z_j|$ by $\min(K,|Z_j|)$ costs $O_t(1/K)$ using $\mathbb E Z_j^2\le C$ and $\sum_{j\le m}\sqrt{\lambda_j}/A=O(1)$. For fixed $K$ the dyadic-block normal argument applies to the bounded clipped mark. The ends of the central size range have vanishing weighted mass as the interior interval expands. Sending $K\to\infty$ therefore proves that the central numerator divided by $A$ tends in $L^1$ to $F(t)\mathbb E|G|$. [Block argument and mean comparisons](./critical-sampling.md)

## Replacing the outer numerator by a path sum

For large $n$ we have $\lambda_j<1$ throughout $j>m$. At a positive count $r$ the absolute residual is then $(r-\lambda_j)/\sqrt{\lambda_j}$. On $m<j\le n/8$, the uniform variance estimate implies
$$
 \mathbb E[N_j(N_j-1)]\le M_j^2+C M_j/H_j,\qquad M_j=\mathbb E N_j=O(\lambda_j).
$$
For every integer $r\ge1$, $r^{3/2}-r\le r(r-1)$, and for $r\ge2$, $r^{3/2}\le2r(r-1)$. The tilt is one at $r=1$ and uniformly bounded at all observed counts. Consequently
$$
 \mathbb E\left|\sqrt{N_j}e^{tY_j}|Z_j|-N_j/\sqrt{\lambda_j}\right|
 \le C_t\left\{\frac{\mathbb E[N_j(N_j-1)]}{\sqrt{\lambda_j}}
                     +\sqrt{\lambda_j}\,\mathbb E N_j\right\}
 \le C_t\sqrt{\lambda_j}(\lambda_j+1/H_j),
$$
with zero contribution from $N_j=0$. The bounds $\lambda_j\le C m^2/j^2$ and $\sqrt{\lambda_j}/H_j\le C\sqrt n/(j\sqrt{\log j})$ show that the two terms sum to $O(\sqrt{nL})$, where $L=\log n$. For $j>n/8$, disjointness of the size-$j$ clades gives $N_j\le8$, and $1/\sqrt{\lambda_j}=O(\sqrt{n/L})$. The expected number of clades larger than $\lfloor n/8\rfloor$ is $O(L)$ by the large-clade bound. This bounds both outer expressions on that final range by $O_t(\sqrt{nL})$ in expectation. Thus replacing the entire outer numerator by $\sum_{j>m}N_j/\sqrt{\lambda_j}$ has normalized $L^1$ error $O_t(1/L)$. [Variance and expected number above a cutoff](./growing-counts.md)

Given a tree, draw a uniform leaf and follow its ancestral path down from the root. Each internal vertex of size $s$ is on the path with probability $s/n$. Let $\mathbb E_{\rm leaf}$ condition on the tree, and let $S_k$ be the size at step $k$ of the path. Then
$$
 \frac1A\sum_{j>m}\frac{N_j}{\sqrt{\lambda_j}}
  =\frac nA\mathbb E_{\rm leaf}\sum_{S_k>m}\frac{1}{S_k\sqrt{\lambda_{S_k}}}
  =\frac{\sqrt{\zeta(2)}}{L^{3/2}}\mathbb E_{\rm leaf}
      \sum_{S_k>m}\frac{1+O(1/L)}{\sqrt{\log S_k}} .
 \tag{1}
$$
The last error is uniform over $m<s\le n$, by the harmonic number formula. The first equality is finite double counting for arbitrary vertex rewards. Its rational version, including the cutoff, is checked in Lean. [Finite leaf–vertex identity](./CriticalSampling.lean) · [Tagged-leaf heights in this model](https://arxiv.org/abs/2302.05066)

## Concentration along the tagged branch

Under the joint tree and leaf law, the next size given $s$ equals $i<s$ with probability $1/[(s-i)H_{s-1}]$. This follows by choosing the size-$i$ child with probability $i/s$ in each root-split orientation, counting both children in a balanced split. Let $\tau=\min\{k:S_k\le m\}$. Put $u=\log s$ and $D=\log(s/i)$ for one downward step. For $r=1,2$,
$$
 \mathbb E_s D^r=\frac{1}{sH_{s-1}}\sum_{i=1}^{s-1}
               \frac{(-\log(i/s))^r}{1-i/s}.
$$
These Riemann sums before division by $H_{s-1}$ converge to their integrals on $(0,1)$. At zero the integrands are bounded by twice $(-\log x)^r$ on $(0,1/2]$, and right-endpoint sums of this decreasing majorant on the first $\varepsilon s$ cells are bounded by its integral there. Both functions are bounded at one. At $r=1$, expanding $(1-x)^{-1}$ and integrating gives $\sum_{k\ge1} k^{-2}=\zeta(2)$. Thus, uniformly for $s>m$, $\mathbb E_s D=(\zeta(2)+o(1))/u$ and $\mathbb E_sD^2=O(1/u)$.

The total decrease of log size is at most $L$, while each pre-stop step has expected decrease at least $c/L$. Hence $\mathbb E\tau=O(L^2)$. For $f(u)=u^{3/2}$,
$$
 0\le \tfrac32\sqrt u\,D-[f(u)-f(u-D)]\le\frac{3D^2}{4\sqrt u},
$$
by integrating $\sqrt u-\sqrt{u-v}\le v/\sqrt u$. The conditional mean decrement of $f$ is therefore $(3\zeta(2)/2+o(1))/\sqrt u$ uniformly for $s>m$. Its conditional second moment is at most $C u\,\mathbb E_sD^2=O(1)$. The sum of its centered increments until $\tau$ has $L^2$ norm $O(L)$ by orthogonality. All paths are finite, with $\tau<n$.

The overshoot below $\log m$ is at most the final $D$. Since $\mathbb E\sum_{k<\tau}D_k^2=O(\mathbb E\tau/\log m)=O(L)$, this overshoot divided by $L$ tends to zero in $L^1$. It follows that $(\log S_\tau/L)^{3/2}\to2^{-3/2}$ in $L^1$, using $0\le \log S_\tau/L\le1$. The expected sum of $1/\sqrt{\log S_k}$ to the cutoff is $O(L^{3/2})$ by the step bound. Telescope $f$ from $S_0=n$ down to $S_\tau$ and divide by $L^{3/2}$. The centered increments and uniform drift error vanish in $L^1$, giving
$$
 \frac{1}{L^{3/2}}\sum_{k<\tau}\frac{1}{\sqrt{\log S_k}}
       \longrightarrow \frac{2(1-2^{-3/2})}{3\zeta(2)}
       \quad\text{in }L^1 .
$$
Conditional expectation over the leaf is an $L^1$ contraction. Equation (1) now proves convergence of the outer statistic of a single tree to $B_*$. Combining the two parts and using $S_n(t)/A\to F(t)>0$ yields the stated first absolute moment.

For $0<q<1$ the contribution from $|Z_J|>K$ to the conditional $q$th moment is at most $K^{q-1}\langle |Z_J|\rangle_{n,t}$, which vanishes in probability when first $n$, then $K$, tends to infinity. Apply the weak limit to truncated powers. For $q>1$ the root alone has $N_n=1$ and $\lambda_n\sim L/(\zeta(2)n)$. Its contribution to the conditional moment is asymptotic in probability to
$$
 \frac{\zeta(2)^{q/2}}{F(t)}\frac{n^{(q-1)/2}}{L^{(q+3)/2}},
$$
which diverges. This lower bound leaves the sharp growth rate of the full moment open.

## Finite verification

At 18 leaves the ordinary tree followed by the square-root draw has first absolute moment between 0.9324988940 and 0.9324988941. At 256 leaves the expected outer numerator divided by $A$ lies between 0.3412425386 and 0.3412425387. Its linear replacement lies between 0.3673324134 and 0.3673324135. At this larger host the reported ratio 1.320301689 is the total expected numerator divided by the expected mass, which weights trees in proportion to their sampling mass. Ordinary tree expectations with normalization inside the tree are reported through 18 leaves.

A second calculation enumerates the small trees and uses 1,024-bit marked-subset inversion for the marginal count laws at 32, 64, 128 and 256 leaves. It also computes all four outer linear expectations directly from a backward recursion on the tagged path. The Lean result covers the finite identity for rational rewards. Extension of that identity to real rewards uses the same finite sum by incidence. The distributional and asymptotic moment proofs require mathematical review. [Finite results](./results/critical-sampling.json) · [Independent verification](./results/critical-sampling-verification.json) · [Reproduction commands](./critical-sampling.md)

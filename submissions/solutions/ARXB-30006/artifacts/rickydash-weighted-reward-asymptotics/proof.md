# A correction to weighted clade visits in the critical beta-splitting tree

A path from the root to a uniformly sampled leaf visits a decreasing sequence of clade sizes. Let $T_nf$ be its expected total reward, with $f(m)$ paid on visiting size $m\ge2$, and let $U_nf$ be the approximation obtained by substituting the infinite-tree visit probabilities. For regularly varying rewards, the approximation admits an explicit correction. For example, for every $p>1$ the expected sum of the $p$th powers of all internal clade sizes is asymptotic to

$$
\frac{n^p\log n}{\psi(p)-\psi(1)}.
$$

At $p=3/2$ the coefficient is $1/(2-2\log2)\simeq1.629446$. No sampling of observed phylogenies is involved.

The survey poses the weighted-visit problem in Ansatz 20 and asks about sums of powers of subtree sizes in Open Problem 16. PR #3836 and its Lean extension already give counterexamples to both universal clauses and exact finite identities for binomial rewards. The result here applies to an entire class with arbitrary slowly varying factors, including noninteger powers, and identifies when small clades change the leading correction. Its starting inputs are the published occupation formula and Mellin expansion. [Original questions, §§4.7 and 6.2](https://arxiv.org/html/2303.02529v3) · [Earlier PR](https://github.com/Okidoki9903/unsolved-science/pull/3836) · [Finite Lean extension](https://github.com/RickyDash/unsolved-science/commit/e0d7f0f341e8137cebd219bf1d2422fff73dd839) · [Aldous and Janson IV, §§4–6](https://arxiv.org/html/2412.12319)

## Statement

Write $N=n-1$, $H_j=\sum_{i=1}^j1/i$, $c=1/\zeta(2)$ and $g_j=H_j f(j+1)$, with $g_0=0$. Let $a(n,m)$ be the probability of visiting $m$ from $n$, counting the starting state. Define

$$
T_nf=\sum_{m=2}^n a(n,m)f(m),\qquad U_nf=c\sum_{j=1}^N g_j/j,\qquad D_N=T_nf-U_nf.
$$

Suppose $g_j\ge0$ is finite and eventually positive, and $g_j=j^\alpha L(j)$ with $L$ slowly varying in the usual measurable sense (equivalently use the step interpolation for a regularly varying sequence). Let $s_1\in(-1,0)$ be the largest negative root of $\psi(s)=\psi(1)$, $\beta=1-s_1\simeq1.567354$ and $K=1/\psi'(s_1)\simeq0.1058982$. Here $\psi$ is the logarithmic derivative of the gamma function.

1. For $\alpha>-\beta$,
   $$D_N/g_N\longrightarrow J(\alpha)=\frac{1}{\psi(1+\alpha)-\psi(1)}-\frac{c}{\alpha}.$$
   Use the continuous extension at removable singularities. In particular $J(0)=\zeta(3)/\zeta(2)^2\simeq0.4442506$ and $J(-1)=c$.
2. For $\alpha\le-\beta$ set $A_N=\sum_{j=1}^N g_j\Gamma(j+\beta)/\Gamma(j+1)$. Then
   $$D_N\sim K\frac{\Gamma(N+1)}{\Gamma(N+1+\beta)}A_N.$$
   If $\alpha<-\beta$, $A_N$ tends to a positive finite constant which depends on the whole reward sequence. At $\alpha=-\beta$, both convergence and divergence of $A_N$ are possible. For $g_j=j^{-\beta}$ the equivalent is $K N^{-\beta}\log N$.

## The exact difference as a binomial average

Aldous and Janson give a measure with density $v(x)$ on $(0,1)$ such that $a(n,j+1)/H_j$ is the integral against $v(x)\,dx$ of the probability that $B\sim\mathrm{Bin}(N,x)$ equals $j$. Also $\int_0^1 {N\choose j} x^{j-1}(1-x)^{N-j}\,dx=1/j$ for $1\le j\le N$, by the beta integral. Thus

$$
D_N=\int_0^1\mathbb E[g_B]R(x)\,dx,\qquad R(x)=v(x)-c/x. \tag{1}
$$

The paper proves $R\in L^1(0,1)$, $R(x)=O(x^{\beta-1})$ at zero, and a stronger expansion $R(x)=Kx^{\beta-1}+R_1(x)$ with $R_1\in L^1$ and $R_1(x)=O(x^{\beta_2-1})$ at zero. Here $\beta_2=1-s_2>2$ for the next negative root $s_2\in(-2,-1)$. Its Mellin formula gives $\int x^\alpha R(x)\,dx=J(\alpha)$ for $\alpha>-\beta$. The expansion $\psi(1+t)-\psi(1)=\zeta(2)t-\zeta(3)t^2+O(t^3)$ determines $J(0)$, and the pole of $\psi$ at zero determines $J(-1)$. [Equations (4.8), (5.3) and (6.2)–(6.9)](https://arxiv.org/html/2412.12319)

## Passing a regularly varying reward through the average

Suppose $W\in L^1(0,1)$ and $W(x)=O(x^{b-1})$ near zero. If $\max(0,-\alpha)<\min(b,2)$, then

$$
\frac{1}{g_N}\int_0^1 \mathbb E[g_B]W(x)\,dx\ \longrightarrow\ \int_0^1 x^\alpha W(x)\,dx. \tag{2}
$$

Choose $u$ strictly between the two sides of the hypothesis. Potter's bounds give $g_j/g_N\le C (N/j)^u$ for $1\le j\le N$ and large $N$. This includes finitely many small $j$ by increasing $C$, since $N^u g_N\to\infty$. For $j\ge1$, $(j+1)(j+2)\le6j^2$. The binomial identity

$$
(N+1)(N+2)x^2\,\mathbb E\frac1{(B+1)(B+2)}=\Pr\{\mathrm{Bin}(N+2,x)\ge2\}\le1
$$

follows by shifting the binomial index by two. Jensen's inequality for the concave power $u/2$ gives $\mathbb E[(N/B)^u\mathbf1_{B\ge1}]\le6^{u/2}x^{-u}$, where the expression inside the expectation is defined to be zero at $B=0$. This dominates the integrand against $|W|$. For each fixed $0<x<1$, $B/N\to x$ in probability. On $B\ge Nx/2$, uniform convergence for regularly varying functions gives $g_B/g_N-(B/N)^\alpha\to0$ uniformly. On $B<Nx/2$ the binomial lower-tail probability falls exponentially, which dominates the Potter bound $C N^u$. This proves pointwise convergence of the expectation, then (2) follows by dominated convergence. The argument needs no monotonicity of the reward. [Uniform convergence and Potter bounds, *Regular Variation*, Chapter 1](https://www.cambridge.org/core/books/regular-variation/A71D6C4A65CFC1806E1DB7109128A358)

Taking $W=R$ and $b=\beta<2$ proves the first case. `Binomial.lean` verifies first and second factorial size bias from independent Bernoulli trials, then proves the inverse-moment bound over the rationals. The binomial inequality over real $x$ also follows from the displayed finite identity or by polynomial continuity from rational $x$ for each fixed $N$.

## At and below the first Mellin pole

The first power in $R(x)$ has an exactly integrable binomial average. Direct beta integration gives

$$
\int_0^1\mathbb E[g_B] x^{\beta-1}\,dx
=\frac{\Gamma(N+1)}{\Gamma(N+1+\beta)}\sum_{j=1}^N g_j\frac{\Gamma(j+\beta)}{\Gamma(j+1)}. \tag{3}
$$

For $\alpha<-\beta$ choose $\beta<\gamma<\min(2,\beta_2,-\alpha)$. Then $g_j\le C j^{-\gamma}$ for $j\ge1$. The inverse-moment bound in the proof of (2) gives $\int\mathbb E[g_B]|R_1(x)|\,dx=O(N^{-\gamma})$. The gamma-ratio asymptotic shows $A_N\to A_\infty\in(0,\infty)$, so (3) supplies the leading term.

For $\alpha=-\beta$, (2) with $W=R_1$ bounds the residual by $O(g_N)$. Write $g_N=N^{-\beta}L(N)$. The summand of $A_N$ is asymptotic to $L(j)/j$. For each fixed $h>0$, summing over $Ne^{-h}\le j\le N$ and using uniform slow variation yields $\liminf A_N/L(N)\ge h$. Thus $A_N/L(N)\to\infty$ even when $A_N$ converges, making $g_N=o(N^{-\beta}A_N)$. This proves the critical case. [Gamma-ratio asymptotic](https://dlmf.nist.gov/5.11#iii)

## Implications for the conjecture and for subtree sizes

For $\alpha>0$, Karamata summation gives $U_nf\sim c g_N/\alpha$. Combining this with the first case yields

$$
T_nf\sim\frac{g_N}{\psi(1+\alpha)-\psi(1)},\qquad \frac{T_nf}{U_nf}\to\frac{\zeta(2)\alpha}{\psi(1+\alpha)-\psi(1)}>1.
$$

Indeed $\psi(1+\alpha)-\psi(1)=\int_0^1(1-x^\alpha)/(1-x)\,dx<\alpha\int_0^1(-\log x)/(1-x)\,dx=\alpha\zeta(2)$. At positive integer indices the constant agrees with the finite binomial-reward examples in PR #3836. [Digamma integral](https://dlmf.nist.gov/5.9#ii)

At index zero the original approximation holds in its applicable sense. If $\sum g_j/j$ diverges, its partial sum divided by $g_N$ tends to infinity by the same fixed-log-interval argument used for $A_N$. Thus $T_nf/U_nf\to1$. If the sum converges, those moving interval sums tend to zero and $g_N\to0$, so $T_nf\to U_\infty f$. At negative indices $U_\infty f$ is finite and both cases of the theorem give $D_N\to0$. The published power-decay convergence theorem covers these negative-index limits. The correction and critical transition describe their rate. [Brandenberger, Chin and Mossel, §1.1](https://arxiv.org/html/2505.24821v3#S1.SS1) · [Svihla on pointwise occupation](https://arxiv.org/abs/2611.00347) · [Prior two-size bound on the fork](https://github.com/RickyDash/unsolved-science/tree/research/arxb-30006-uniform-occupation)

For the whole tree, a size-$m$ clade contains the tagged uniform leaf with probability $m/n$. Expected sums of $m^p$ over all internal clades therefore equal $n T_nf$ with $f(m)=m^{p-1}$. For real $p>1$, $g_N=H_N(N+1)^{p-1}$ has index $p-1$. Substitution gives the coefficient at the start of this note. Song’s prior Theorem A already gives this first-order mean for all real $p>1$, and Theorem C gives a second term for polynomial tolls with a power-saving remainder. This calculation recovers the first term as an application. The contribution of this note is the correction to the occupation surrogate for general regularly varying rewards, including the Mellin-pole transition. The analysis here covers expectations. Sparse rewards that lack regular variation are outside the theorem. [Open Problem 16](https://arxiv.org/html/2303.02529v3#S6.SS2) · [Song, Theorems A and C](https://doi.org/10.5281/zenodo.23201157)

## Reproduce

The calculation in `check.py` tests the finite integral identity using all single-state rewards up to 24, checks the binomial inverse-moment identity independently, and compares a direct recursive average over tree splits with the tagged-path computation. It also prints finite-size illustrations of the three asymptotic regimes. At $N=2048$, the normalized difference for $g_j=\sqrt j$ is 0.41358652 against a limit of 0.41359147. The critical example gives 0.16314852 against 0.10589823, illustrating the slow approach when a logarithm separates the main term from the remainder. For the fast-decaying example $g_j=1/[(j+1)(j+2)]$, the constant uses $A_\infty=\Gamma(\beta)[1/(2-\beta)-1/2]$, obtained by integrating $(1-x)((1-x)^{-\beta}-1)$ on the unit interval. From this directory, run

```sh
python -m pip install -r requirements.txt
python check.py > replay.json
cmp replay.json checks.json
```

From the repository root with Lean 4.36.0 on PATH, run

```sh
python tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/ARXB-30006/artifacts/rickydash-weighted-reward-asymptotics/Binomial.lean
```

The infinite limits use the written argument and the primary paper's Mellin expansion. The finite numerical illustrations are cross-checks at specified sizes.

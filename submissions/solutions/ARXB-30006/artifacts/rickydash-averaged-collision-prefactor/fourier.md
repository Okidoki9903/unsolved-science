# Arithmetic equidistribution of tree-shape collision weights

For two independent critical beta-splitting trees, the logarithmically averaged shape-collision prefactor is the same on **every fixed leaf-count residue class**. It equals 2 for unordered children and 4 for ordered children under the normalization below. More generally, every fixed real moment order $s\ge1$ has uniform Fourier cancellation on closed arcs of the unit circle separated from 1. This rules out a leading oscillation of any fixed period in the averaged collision mass. A pointwise equivalent for individual tree sizes remains open. [Aldous and Janson, §4.6](https://arxiv.org/html/2303.02529v3#S4.SS6) · [Previously established positive average](./proof.md) · [Earlier collision-rate PR](https://github.com/Okidoki9903/unsolved-science/pull/2311)

## Statement

Write $S_s(n)=\sum_T p_n(T)^s$ for the shape moment of an $n$-leaf tree and $\rho_s=\lim S_s(n)^{1/n}$. Keep child order consistently or forget it consistently. Put $c_s=2^{s-1}$ for ordered children and $c_s=1$ for unordered children. Write $a_n=S_s(n)/(c_s n^s\rho_s^n)$. For every compact $K\subset\{z:|z|=1,\ z\ne1\}$ and fixed $L>0$,

$$\sup_{\zeta\in K}\ \sup_{0\le x\le L}
\left|\sum_{n\le \exp(Tx)} a_n\zeta^n\right|=o(T^s)\quad(T\to\infty). \tag{1}$$

In particular, for each fixed integer $q\ge2$ and residue $r$,

$$\sum_{\substack{n\le N\\n\equiv r\pmod q}}\frac{S_s(n)}{n^s\rho_s^n}
\sim \frac{c_s}{q}(\log N)^s. \tag{2}$$

For $s=2$, divide (2) by $\sum_{2\le n\le N,\ n\equiv r\pmod q}(\log n)/n\sim(\log N)^2/(2q)$. This gives the stated classwise mean of $S_2(n)/(n\log n\,\rho_2^n)$. For irrational $\theta/(2\pi)$ the phases $e^{in\theta}$ are also equidistributed on the circle under the probability weights $a_n/\sum_{j\le N}a_j$ for $n\le N$.

## Inputs and bounds on individual terms

The previous proof establishes $P_N=\sum_{n\le N}a_n\sim(\log N)^s$ and, with $H_0=0$,

$$2H_{n-1}^s a_n=\sum_{i+j=n}a_i a_j-e_n,\qquad e_{2m+1}=0,\quad 0\le e_{2m}\le\alpha a_m^2,\quad 0\le\alpha<1. \tag{3}$$

Here all convolution indices are positive. For $n=1$ both sides vanish. The ordered convention has zero correction. The unordered correction comes from identical children. Positive-coefficient asymptotics alone do not imply (1), since a sequence supported only on even indices can have the same cumulative growth. The rest of the argument also uses (3) and $a_1>0$. [Derivation and proof of the cumulative equivalent](./proof.md)

Let $r_t=\exp(-e^{-t})$, $P(t)=\sum a_n r_t^n$, and $M(t)=\sup_n a_n r_t^n$. The positive average gives $P(t)\sim t^s$ by Abel summation. The cumulative functions $P_{\lfloor e^{tx}\rfloor}/t^s$ converge uniformly to $x^s$ on every compact interval $0\le x\le L$. They converge pointwise, including at zero, and they are nondecreasing with a continuous limit. Consequently

$$\max_{n\le e^{Lt}} a_n=o(t^s),\qquad M(t)=o(t^s). \tag{4}$$

For the first bound, every single coefficient is a jump of the cumulative function, apart from the vanishing initial mass. For the second use $L=2$ and the exponential tail. More explicitly, for fixed $b>0$, $\eta>0$ and $k\ge0$,

$$\sum_{n>\exp((1+\eta)bt)}(1+\log n)^k a_n r_{bt}^n=o(1). \tag{5}$$

Indeed $a_n\le C(1+\log n)^s$ by the positive cumulative bound. For sufficiently large $t$ the factor $\exp(-n e^{-bt}/2)$ dominates $(1+\log n)^{s+k}$ uniformly in this range, and the remaining geometric tail is at most $O(e^{bt}\exp(-e^{\eta bt}/2))$.

## A uniform gap from complete phase alignment

For $|\zeta|=1$ define $F=\sum a_n r_t^n\zeta^n$ and

$$D(t,\zeta)=P(t)-\Re F=\sum_n a_n r_t^n(1-\Re\zeta^n),\qquad
W(t,\zeta)=\sum_n H_{n-1}^s a_n r_t^n(1-\Re\zeta^n).$$

The weights defining both quantities are nonnegative. On $K$ and $t\ge1$ we have $D\ge a_1 r_1\min_{\zeta\in K}(1-\Re\zeta)>0$ for nonempty $K$. We prove

$$\liminf_{t\to\infty}\inf_{\zeta\in K}D(t,\zeta)/t^s>0. \tag{6}$$

Multiply (3) by $r_t^n(1-\Re\zeta^n)$ and sum. The convolution gives $P^2-\Re(F^2)=2PD-D^2+(\Im F)^2$. For any unit $w$, $1-\Re(w^2)\le4(1-\Re w)$. Using (4), the correction is bounded above by $4\alpha M(t)D$. We obtain

$$2W\ge 2PD-D^2-4\alpha M(t)D. \tag{7}$$

Suppose (6) fails. Take $\zeta_j\in K$ and $T_j\to\infty$ with $D(T_j,\zeta_j)/T_j^s\to0$. Minimize $D(u,\zeta_j)/u^s$ over $1\le u\le T_j$, and call a minimizer $t_j$. Continuity follows from absolute convergence on compact $u$ intervals. The uniform positive lower bound for $D$ forces $t_j\to\infty$. Write $t=t_j$ and keep the corresponding $\zeta_j$ fixed. Then $D(t)/t^s\to0$ and

$$D(t/2)\ge 2^{-s}D(t). \tag{8}$$

From (7), $\liminf W/(t^sD(t))\ge1$. On the other hand, by (5) at scale $t/2$, the contribution to $D(t/2)$ from $n>\exp(3t/4)$ is $o(1)$. Since $r_{t/2}\le r_t$, (8) ensures a fraction at least $2^{-s}-o(1)$ of $D(t)$ comes from $n\le\exp(3t/4)$. For these indices $H_{n-1}\le3t/4+1$. For the remaining indices up to $\exp((1+\eta)t)$ it is at most $(1+\eta)t+1$. The still larger harmonic-weighted tail is $o(1)$ by (5), uniformly in $\zeta$. Therefore

$$\limsup W/(t^sD(t))\le 2^{-s}(3/4)^s+(1-2^{-s})(1+\eta)^s.$$

Sending $\eta\downarrow0$ makes this strictly less than one. This proves (6).

## The twisted limiting measure vanishes

For any $T_j\to\infty$ and $\zeta_j\in K$ put

$$\nu_j=T_j^{-s}\sum_{n\ge1}a_n\zeta_j^n\,\delta_{\log n/T_j}.$$

Their variations are bounded locally by the positive measures, which converge vaguely to $d(x^s)$ on $[0,\infty)$. Pass to a vaguely convergent subsequence. Its complex limit $\nu$ satisfies $|\nu|\le d(x^s)$ by testing against continuous compactly supported functions. Hence $b(x)=\nu([0,x])$ is continuous with $b(0)=0$, and the discrete cumulative functions converge to it at each $x$. The latter follows by approximating the interval cut from both sides and bounding the error by the positive measure.

Multiply (3) by $\zeta_j^n$. In the product convolution, $\log(i+j)/T_j$ differs from $\max(\log i,\log j)/T_j$ by at most $(\log2)/T_j$. On compactly supported continuous tests this has vanishing effect by uniform continuity and the local variation bound. The product measures converge on compact rectangles by approximation with finite sums of product functions. The total variation of the rescaled diagonal correction on $[0,L]$ is at most $\alpha T_j^{-2s}\max_{m\le e^{LT_j}}a_m\,P_{\lfloor e^{LT_j}\rfloor}=o(1)$ by (4). Also $H_{n-1}/T_j$ differs from $\log n/T_j$ uniformly by at most $1/T_j$. Passing to the limit, then evaluating on $[0,x]$, gives

$$ b(x)^2=2\int_{[0,x]} y^s\,d\nu(y). \tag{9}$$

The maximum of two log sizes lies in $[0,x]$ exactly when both lie there, which gives the square on the left. The Stieltjes product rule for continuous functions of bounded variation gives $d(b^2)=2b\,d\nu$, also for complex $b$ by bilinearity. Thus $(b(x)-x^s)d\nu(x)=0$.

For fixed $x>0$, (6) bounds $D(T_j x/2,\zeta_j)$ below by $c(T_jx/2)^s$ for all sufficiently large $j$. Discarding $n>e^{T_jx}$ loses $o(1)$ by (5), and removing the Abel weights only increases the remaining nonnegative sum. Hence $x^s-\Re b(x)\ge c(x/2)^s$. The continuous multiplier $b(x)-x^s$ is nowhere zero on $(0,\infty)$. Dividing by it on compact subsets gives $\nu=0$ there, and the limit has no atom at zero. Every subsequential limit vanishes. The bound on variations by the positive cumulative functions, whose limit is continuous, makes the convergence uniform in $x$ on compact intervals. Since the argument allowed arbitrary varying $\zeta_j\in K$, (1) follows.

Finite Fourier inversion now gives (2). Subtraction gives the same class proportions on every fixed logarithmic interval $N^u<n\le N^v$ with $0\le u<v$. Testing against trigonometric polynomials gives the assertion for irrational rotations. Abel summation also gives $\sup_{\zeta\in K}|\sum a_n r_t^n\zeta^n|=o(t^s)$, using (1) on a compact interval and (5) for its tail.

The proof allows any fixed modulus. It gives no quantitative rate as the frequency approaches zero, no short-interval equivalent and no estimate of an individual coefficient on the scale $(\log n)^{s-1}/n$. The logarithmic limit, the compactness argument and the uniform gap (6) are written proofs. The accompanying exact finite checks verify the twisted convolution and the diagonal bound directly on enumerated tree laws. The Lean file checks the ordered-field inequalities used in (7) and in the early-mass contradiction.

## Reproduce the finite checks

The uniform estimate on closed arcs feeds a radial integral equation. This gives analytic continuation across every unit phase except 1. [Proof and exact checks](./continuation.md)

The standard-library script enumerates 4,851 ordered child-tree pairs over four finite size cutoffs. It computes the parent masses both with and without orientations, including identical children. Direct enumeration agrees with 1,344 cyclic convolution checks for moduli 2, 3, 4, 5 and 7 and 384 complex-square and deficit checks at six rational unit phases. Ninety-six cases have nonzero phase correction from identical children. Scaling the coefficients by any geometric factor preserves the finite quadratic identity, so these tests require no numerical estimate of $\rho_s$. They check the identities used in the proof at finite size. [Checker](./fourier_check.py) · [Exact output](./fourier-checks.json)

From this directory run the commands below.

```sh
python fourier_check.py > fourier-replay.json
cmp fourier-checks.json fourier-replay.json
```

The repository command in [the positive-average proof](./proof.md) compiles the accompanying Lean file and rechecks its kernel export. Lean 4.36.0 passed the axiom audit on 30 declarations. The new theorems are `CollisionFourier.double_phase_deficit`, `CollisionFourier.abel_deficit_lower` and `CollisionFourier.early_mass_gap`. [Formal finite steps](./Prefix.lean)

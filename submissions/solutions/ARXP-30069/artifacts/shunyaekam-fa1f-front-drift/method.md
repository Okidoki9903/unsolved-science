# A front-speed bound and its finite-ring mixing consequence

We use the one-dimensional FA-1f process and the survey's rate convention. An infected site becomes healthy at rate $p=1-q$, and a healthy site becomes infected at rate $q$, in either case only if a nearest neighbor is infected. Start from a finite, nonempty infected set on $\mathbb Z$. The total birth rate is at most twice $q$ times the number infected, so comparison with a pure birth process gives nonexplosion from finite seeds. Section 6 of Martinelli, Shapira and Toninelli studies linear growth and supplies a finite-speed bound prior to proving its lower growth bound. Our bound explicitly tracks the small-$q$ speed and gives the all-$q$ ring mixing lower bound below. [Survey, §1.1 and §6](https://arxiv.org/html/2510.20461v1) · [Front results at large $q$](https://arxiv.org/abs/1803.08761) · [Interval cutoff at large $q$](https://arxiv.org/abs/2103.00019)

Let $R$ be the rightmost infected site and let $I,J,K$ be the indicators of infection at $R-1,R-2,R-3$. Define
$$
D=2(2+p^2),\quad \alpha=\frac{p(2+p)}{D},\quad
\gamma=\frac{p^2}{D},\quad
F=R-\alpha I-\gamma IJ,\quad
v_*=\frac{2q^2}{2+p^2}.
$$
The generator $\mathcal L$ satisfies the exact identity
$$
\mathcal L F
=v_*-\gamma\bigl[q(1-I)J+pIJK\bigr]\le v_*.
$$
To see this, if $I=0$, the right advance at rate $q$ increments $R$ and sets $(I,J)$ to $(1,0)$. The site $R-1$ becomes infected at rate $q$, changing $I$ from 0 to 1. Their combined contribution is $q-2q\alpha-q\gamma J$. If $I=1,J=0$, the right advance and infection at $R-2$ each turn on $IJ$, while healing at $R$ and $R-1$ each turn off $I$. Their combined drift is $q-p+2p\alpha-2q\gamma$. If $I=J=1$, the right advance preserves the correction. Healing at $R-1$ removes $\alpha+\gamma$, and healing at $R-2$ removes $\gamma$. Healing at $R$ moves it back one and replaces $J$ with $K$. Their combined drift is $q-p+p\alpha+(3-K)p\gamma$. Substitution gives the identity in all cases. No other sites affect $F$ in one jump.

Every jump of $F$ has absolute size at most 1. On a front advance the correction can only increase, and on a retreat it can only decrease, by at most $\alpha+\gamma\le1$. At most four sites can change $F$, each at rate at most one. For $\theta>0$ it follows from $e^{\theta x}-1-\theta x\le e^\theta-1-\theta$ for $|x|\le1$ that
$$
\frac{\mathcal L e^{\theta F}}{e^{\theta F}}\le
\theta v_*+4(e^\theta-1-\theta).
$$
The nonnegative exponential process with this deterministic drift subtracted from its exponent is a supermartingale by the generator inequality, with localization for the unbounded coordinate. Since $R-\alpha-\gamma\le F\le R$, a singleton infection at 0 satisfies
$$
\Pr\!\left[\sup_{s\le t} R_s\ge \ell\right]\le
\exp[-\theta(\ell-\alpha-\gamma-v_*t)+4t(e^\theta-1-\theta)].
$$
Reflection gives the same bound for the left front. More generally, shift the bound by the appropriate initial front. For each fixed $q$ and $\varepsilon>0$, taking $\ell=(v_*+\varepsilon)t$ and small enough fixed $\theta$ gives exponential decay as $t$ grows. Borel–Cantelli at integer times therefore gives an almost-sure upper limit $v_*$ on either front's outward speed. For $q\downarrow0$ this ceiling is asymptotic to $(2/3)q^2$.

## Consequence for ring mixing

On the $N$-cycle restrict to the nonempty communicating class. Its stationary distribution is independent infection bits of density $q$ conditioned on nonemptiness, by detailed balance of each legal flip. From a singleton at 0, couple the ring dynamics with the process on the line until one line front reaches distance $\ell<N/2-1$. Before this time they see the same site clocks and healthy exterior, since no infection has wrapped around. Set
$$
t_N=\frac{(1-\varepsilon)N}{2v_*},\qquad
\ell=\left\lfloor\frac{(1-\varepsilon/2)N}{2}\right\rfloor
$$
for any fixed $0<\varepsilon<1$. For a sufficiently small fixed $\theta$ depending on $q$ and $\varepsilon$, the preceding bound is exponentially small in $N$ for both fronts. Hence at $t_N$ the chain from the singleton is still supported within the indicated arc with probability $1-e^{-\Omega(N)}$. Under stationarity, the probability of no infection outside that arc is at most
$$
\frac{(1-q)^{N-2\ell-1}}{1-(1-q)^N}=e^{-\Omega(N)}.
$$
The total variation distance at $t_N$ converges to 1 exponentially in $N$, for fixed $q,\varepsilon$. Therefore for every fixed mixing tolerance $\delta\in(0,1)$,
$$
\liminf_{N\to\infty}\frac{t_{\mathrm{mix}}^{(N)}(\delta)}{N}
\ \ge\ \frac{1}{2v_*}
=\frac{2+(1-q)^2}{4q^2}.
$$
The same proof applies on a path with healthy exterior and a singleton at its midpoint, since the comparison arc stays strictly inside the path and the stationary law is the same conditioned product measure. This establishes the lower side of the mixing problem on the ring and on the path with healthy exterior. A matching lower bound on the spreading speed, a matching mixing upper bound, and cutoff remain separate questions.

## Exact check and prior work

The code enumerates local legal flips independently of the drift derivation. Multiplying through by $D$ makes the two sides of the generator identity degree at most three in $q$ for each of the eight local configurations. Checking four distinct rational points proves each polynomial identity. No stochastic estimates enter the replay.

~~~bash
python3.12 submissions/solutions/ARXP-30069/artifacts/shunyaekam-fa1f-front-drift/check_front.py
~~~

The earlier merged audit considered a distinct East model on a small ring. The open submission on the same catalog ID concerns stationary laws in two dimensions and a lower bound on the growth of the vacancy count in one dimension. The present argument is for the symmetric one-spin-facilitated front in one dimension. [PR #526](https://github.com/Okidoki9903/unsolved-science/pull/526) · [PR #3066](https://github.com/Okidoki9903/unsolved-science/pull/3066)

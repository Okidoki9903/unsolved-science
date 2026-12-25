# Which bud is extended in a finite critical beta-splitting tree?

The growth rule for the continuous-time critical beta-splitting tree adds one new leaf. Conditional on reaching an old bud before the stopping clock rings, the bud is extended into a pair of leaves, called a cherry. A **branch extension** extends one member of an old cherry. A **side-bud extension** extends an old leaf whose sibling clade has at least two leaves. The third outcome is insertion of a side bud before reaching the old leaf. Write $B_t,E_t$ for the unconditional probabilities of the two extension events in the step from $t-1$ to $t$ leaves, for $t\ge3$. The tree includes the new, distinguished leaf. [Growth construction and Figure 5](https://arxiv.org/html/2412.09655v1#S2) · [Aldous and Janson, Appendix D and Open Problem 20](https://arxiv.org/html/2303.02529v3#A4)

**Finite bias.** A branch extension is strictly more likely than a side-bud extension at every such step. Write $D_t=B_t-E_t$ and $\Delta f_t=f_{t+1}-f_t$. For all $t\ge4$ and integers $h\ge0$,
$$(-1)^h\Delta^h D_t>0.$$
In particular the gap strictly decreases and its successive drops strictly decrease. The first two values are $D_3=2/3$ and $D_4=1/11$. With $r$ the smallest positive solution of $\psi(-r)=\psi(1)$, $\psi=\Gamma'/\Gamma$,
$$D_t\sim C t^{-(1+r)},\qquad C=\frac{(1+r)\Gamma(2+r)}{\psi'(-r)}.$$
Numerically $1+r\simeq1.567354$ and $C\simeq0.231600$. For each fixed $h$, $(-1)^h\Delta^hD_t\sim C(1+r)^{\overline h}t^{-(1+r+h)}$, where the rising factorial is 1 at $h=0$.

**Limiting symmetry.** In the published reverse fringe process, condition on the new leaf belonging to a cherry. The size of the clade beside that cherry has the same law as the first index $d\ge1$ at which an independent uniform rank is smaller than an initial uniform rank. Interchanging the first two ranks exchanges branch and side-bud extension and preserves the sampling law. The limiting probabilities of the three growth events (branch extension, side-bud extension, side-bud insertion) are $(3/\pi^2,3/\pi^2,1-6/\pi^2)$. The survey already identifies the expected equality. The finite bias, its positive moment representation, and the rank-swap interpretation are the additions here.

## Read the growth event from the final shape

Exchangeability and deletion consistency make the new leaf a uniformly marked leaf of the final tree. Deleting that leaf and suppressing its parent reverses the growth step. If its parent has more than two descendant leaves, the mark was inserted on an edge. If its parent is a cherry with a one-leaf sibling, deletion restores an old cherry. If the cherry's sibling has at least two leaves, deletion restores a side bud. A size-three clade has exactly one cherry.

Write $a(t,k)$ for the probability that the ancestral path of a uniform leaf visits a clade of size $k$. A three-leaf clade containing the mark puts it in its unique cherry with probability $2/3$. This proves the finite identities
$$B_t=\tfrac23a(t,3),\qquad B_t+E_t=a(t,2),\qquad D_t=\tfrac43a(t,3)-a(t,2).\tag{1}$$
They hold for ordered and unordered trees because orientation does not affect either event. At $t=3,4$ use $a(3,3)=1$, $a(3,2)=2/3$, $a(4,3)=6/11$ and $a(4,2)=7/11$. These probabilities follow directly from the harmonic descent transitions $P(l,j)=1/[(l-j)H_{l-1}]$, with $H_l=\sum_{i=1}^l1/i$.

## The gap is a moment of a positive measure

For $2\le k<t$, the finite occupation expansion in the main proof of this PR is
$$a(t,k)-a(k)=\frac{H_{k-1}}{\Gamma(k)}\sum_{j\ge1}\frac{\Gamma(t)\Gamma(k+r_j)}{\Gamma(t+1+r_j)\psi'(-r_j)},\qquad a(k)=\frac{H_{k-1}}{(k-1)\zeta(2)}.$$
Here $r=r_1<r_2<\cdots$ are the positive solutions of $\psi(-r_j)=\psi(1)$ and all terms are positive. In (1) the limiting terms cancel. Since $\tfrac43H_2/\Gamma(3)=1$ and $H_1/\Gamma(2)=1$, subtracting these convergent positive series gives, for $t\ge4$,
$$D_t=\sum_{j\ge1}\frac{(1+r_j)\Gamma(2+r_j)\Gamma(t)}{\psi'(-r_j)\Gamma(t+1+r_j)}.\tag{2}$$
Indeed $\Gamma(3+r_j)-\Gamma(2+r_j)=(1+r_j)\Gamma(2+r_j)$. Each summand is strictly positive. [Finite occupation expansion and proof](./proof.md) · [Aldous–Janson Mellin analysis](https://arxiv.org/abs/2412.12319) · [Svihla's small-clade residue asymptotics](https://arxiv.org/abs/2611.00347)

The beta integral and Tonelli's theorem turn (2) into
$$D_t=\int_0^1 x^{t-1}\sum_{j\ge1}\frac{(1+r_j)^2}{\psi'(-r_j)}(1-x)^{r_j}\,dx.$$
Multiplication of this positive integrand by $(1-x)^h$ gives $(-1)^h\Delta^hD_t$. Its integral is strictly positive and finite since $D_4<\infty$. Equivalently, $D_{u+4}$, $u\ge0$, is a Hausdorff moment sequence for a finite positive measure on $[0,1]$.

For fixed $h$, the summands in the last integral are positive multiples of $\mathrm B(t,1+r_j+h)$. Relative to the $j=1$ term, each ratio for $j>1$ decreases in $t$, since its step multiplier is $(t+1+r_1+h)/(t+1+r_j+h)<1$. The gamma ratio asymptotic makes each such ratio tend to zero. Their ratios at $t=4$ are summable. Dominated convergence leaves only the first term, with the constant claimed above. This argument establishes the leading term for every finite-difference order.

## A symmetry in the limiting sampling rule

Theorem 5.1 of Aldous and Janson III gives the first two stages of the limiting tagged shape. The chance of a first jump in ancestral clade size from 1 to 2 is $1/\zeta(2)$. Given this jump, the next size is $2+d$ with probability $1/[d(d+1)]$, $d\ge1$. The sibling clade at each step has the tree law of its size, and subsequent steps use the reverse transition kernel from the attained size. Thus (1) identifies the branch event with $d=1$ and the side-bud extension with $d\ge2$. [Fringe-tree theorem, especially equations (5.2)–(5.3)](https://arxiv.org/html/2412.09655v1#S5)

Take independent uniforms $U_0,U_1,\dots$ and let $d=\min\{k\ge1:U_k<U_0\}$. Conditional on $U_0=u$ this is geometric with success probability $u$. Hence $\Pr(d=k)=\int_0^1u(1-u)^{k-1}du=1/[k(k+1)]$. Sample the sibling's tree of size $d$ and continue the reverse construction using independent randomness. The transposition of $U_0$ and $U_1$ preserves the product law, is its own inverse, and switches $d=1$ with $d\ge2$ almost surely. This gives an event-exchanging coupling of the limiting trees at a cherry. Equation (2) explains why an exact exchange fails at finite size. The coupling acts on a sampler for the fringe. An intrinsic tree automorphism or a local bijection on unmarked finite tree shapes remains open. In particular there is no probability-preserving permutation of *sibling sizes alone* exchanging the two events, since size one has probability $1/2$ and every other individual size has probability at most $1/6$.

## Checks

Run `python check_growth.py > replay.json` followed by `cmp replay.json growth-checks.json` in this directory. The standard-library program enumerates whole tree laws and all possible marked leaves. It compares two ways of finding the growth outcome. One deletes the mark from the final tree. The other starts one leaf earlier and integrates the independent holding-time and stopping clocks along the target path. The enumeration covers 66,194 marked final trees and 17,576 initial tree and target pairs. It also checks 715 finite differences through order 12 and all 5,040 permutations of seven ranks. The infinite-series and limiting results have written proofs.

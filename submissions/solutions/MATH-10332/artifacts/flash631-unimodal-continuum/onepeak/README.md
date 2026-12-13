# One-peak profiles have larger minimum overlap

Every balanced profile on $[-1,1]$ that is nondecreasing up to some point and nonincreasing thereafter has peak signed overlap at least

$$\frac{912245294741647043041}{2394000032685282000000}=0.3810548380479374\ldots.$$

The mode may lie anywhere in the interval, the two flanks may differ, and plateaus and jumps are allowed. Complementation extends the same bound to one-trough profiles. Haugland's reflection-symmetric 51-cell witness has exact peak below `0.380926853433086975`, so the infimum strictly increases under either one-turn restriction. A rational radial-monotone profile is also one-peak and has peak at most `0.381990998347979759`. This gives a bracket for the restricted infimum. [Ten exact lower certificates](certificates.json) · [Shared upper witness](../radial/radial501.json) · [Haugland's original profile](https://arxiv.org/html/1609.08000) · [Exact replay of the two witnesses](../radial/README.md#upper-witnesses-and-distance-from-monotonicity)

## Profile and grid modes

Let $0\le f\le1$ have mass one on $[-1,1]$. Zero-extend $f$ and its complement separately and write $H_f(t)=\int f(x)(1-f(x+t))\,dx$ over their common support. Let $M(f)=\sup_t H_f(t)$.

On $N$ equal cells of width $h=2/N$, let $a_i$ be the cell averages, so $\sum_i a_i=N/2$. If the mode of $f$ lies in cell $j$, then the averages to its left are nondecreasing and those to its right are nonincreasing. Within the crossing cell, the values on the rising part are at least the preceding cell's average, and those on the falling part are at least the succeeding cell's average. Hence $a_j$ is at least the smaller of the two neighboring averages whenever both exist. The whole grid word has a mode in $\{j-1,j,j+1\}\cap[0,N-1]$. At an outer cell the two possible locations are the crossing cell and its single neighbor. The same coverage holds when the mode lies on a boundary between cells.

For a grid word, the directed overlap at $t=dh$ is

$$H_a(d)=h\sum_{\substack{0\le i<N\\0\le i+d<N}}a_i(1-a_{i+d}).$$

Between grid shifts its overlap is affine, which is used in verifying the upper witness. Reflection interchanges signed lags. It suffices to certify the left representative of each grid mode and reuse its reflected certificate on the right.

## Exact weighted grid inequality

For each adjacent pair of candidate grid modes $\ell,\ell+1$, retain all inequalities declaring the rise before $\ell$ and fall after $\ell+1$. The edge between the candidates can have either sign, so this describes precisely the union of those two mode polytopes.

In addition to ordinary signed lags, each grid certificate may use a quadratic expression

$$T_d(a)=\frac{H_a(d)+H_a(-d)}{2}+V(a)\frac{H_a(d)-H_a(-d)}{2},\qquad |V(a)|\le1.$$

For $d>0$ the half difference is $P_d/N$, where $P_d=\sum_{i<d}a_i-\sum_{i\ge N-d}a_i$. The probes used are $P_d/\min(d,N-d)$ and positive or negative spins $2a_i-1$ at the outer cells and candidate modes. The two sums in $P_d$ have $\min(d,N-d)$ uncancelled terms each, which proves the bound on the first probe. For a fixed word, each $T_d$ is a convex combination of the two signed lags. The total weight at distance $d$ is independent of the probe's value, even though the split between the two signs may vary with the profile.

Use homogeneous coordinates $(u,s_0,\ldots,s_{N-2})$ and $s_{N-1}=-\sum_{i<N-1}s_i$, with $u=1$, $s_i=2a_i-1$ on an actual word. Let $g_i$ be the linear forms for the constant, the endpoint lower bounds, the two candidate-mode upper bounds, and the monotone differences outside the omitted edge. They are nonnegative on the stated two-mode polytope. For nonnegative weights on the ordinary lags and the probes, normalized to sum to one, every recorded Gram certificate proves

$$\sum_r w_r T_r-Cu^2-\sum_{i<j}\rho_{ij}g_ig_j
-\epsilon\left((N-1)u^2-\sum_{i<N-1}s_i^2\right)>0$$

for every nonzero homogeneous vector. Here an ordinary lag is also denoted $T_r$. All product coefficients and the padding coefficient $\epsilon$ are nonnegative. The padding term in parentheses is nonnegative on a grid word. Thus the weighted grid value is at least $C$. The checker reconstructs each polynomial from the integer signed pairs, normalizes the weights, clears denominators, and proves every leading principal minor is positive using exact fraction-free elimination.

## Transfer from the cell grid to measurable profiles

Write $f=c+u_1-v_1$ on $[-1,1]$, where $u_1$ contains only the rise and $v_1$ only the fall. Both are nondecreasing, and each has total variation at most one. For example, one can truncate the rising function to its peak level after the mode and keep the falling function zero before the mode. Let $r_i$ and $b_i$ be their within-cell oscillations. Then $r$ is supported on the first $j+1$ cells, $b$ on the last $N-j$ cells, and $\sum r_i,\sum b_i\le1$.

For a lag $d$, use a common uniform position inside each of the two cells at distance $d$. The grid average overlap minus the actual overlap is $h$ times the sum of the covariances of pairs of within-cell values of $f$. By monotonicity, each covariance involving one rising and one falling function is nonnegative before its minus sign in the expansion. By Cauchy–Schwarz and the variance bound for a bounded real variable, the same-kind covariances are at most $r_i r_{i+d}/4$ and $b_i b_{i+d}/4$. Therefore

$$H_a(d)-H_f(dh)\le\frac h4\sum_i(r_i r_{i+d}+b_i b_{i+d}).$$

Choose the weights on the signed lags by evaluating all probes at the grid averages. Let $c_0$ be the resulting weight on zero lag, and for $d>0$ let $c_d$ be half the total weight on $\pm d$. All $c_d$ are determined by the certificate before the probes are evaluated. Then the weighted correction is at most

$$\frac1{2N}\bigl(r^{\mathsf T}W r+b^{\mathsf T}W b\bigr),\qquad W_{iq}=c_{|i-q|}.$$

The trivial upper bound for each quadratic is $\max_d c_d$. Each file row stores $L=C-\max_d c_d/N$ to make this unconditional correction explicit. Recovering $C$ exactly allows a better correction conditional on the real mode cell.

## Sharper conditional correction from clique numbers

On a flank of $k$ cells, normalize a nonzero vector of oscillations to a probability vector $x$. Normalization can only increase the quadratic since its total mass is at most one and all weights are nonnegative. To bound $x^{\mathsf T}W x$, use $c_0\mathbf1\mathbf1^{\mathsf T}$ as a baseline and add an adjacency matrix for each higher edge-weight level. At level $v>c_0$, join two distinct indices when $c_{|i-q|}\ge v$. If $\omega_v$ is this graph's clique number, then $x^{\mathsf T}A_v x\le1-1/\omega_v$. For completeness, mass on two nonadjacent vertices can be moved to one of them without decreasing the quadratic, because it is affine as that mass is redistributed. Iterating leaves a clique. On a clique with $r$ vertices the value is $1-\sum x_i^2\le1-1/r$. This is the Motzkin–Straus argument. [Motzkin and Straus, 1965](https://doi.org/10.4153/CJM-1965-053-6)

For distinct levels $c_0<v_1<\cdots<v_m$ within the flank, let $v_0=c_0$. The upper bound used by the checker is

$$B(k)=c_0+\sum_{i=1}^m (v_i-v_{i-1})(1-1/\omega_{v_i}).$$

The weighted-layer matrix bounds $W$ entrywise, so the inequality holds for every nonnegative probability vector. The code finds each $\omega$ by exhaustive bitset recursion on vertices, anchored at zero. Translating a clique so its leftmost index is zero preserves all edges and leaves it within the same flank. The resulting correction for true mode cell $j$ is at most $(B(j+1)+B(N-j))/(2N)$. Each certified grid value therefore gives a continuum lower value $C-(B(j+1)+B(N-j))/(2N)$ once its grid mode is applicable.

## Complete cover and results

Six certificates on the $N=32$ grid cover grid modes 0 through 11 and their reflected copies. For every real mode in $[-1,-5/16]\cup[5/16,1]$, all of its possible grid modes lie in these ranges. Four certificates on the $N=40$ grid cover grid modes 12 through 19 and their reflected copies. These cover all real modes in $[-7/20,7/20]$. The two ranges overlap and exhaust $[-1,1]$.

At each true mode cell the checker finds the strongest available bound for each possible grid mode, then takes the smallest of those bounds. It checks the union of the real mode intervals at the requested threshold. This yields the uniform lower at the top, with the smallest bound on the two true mode cells adjacent to zero on the $N=40$ grid. Every positive-definite matrix and every mode interval is checked in exact arithmetic.

The shared upper witness uses 501 equal cells and a centered peak. Its largest overlaps are at signed cell lags $-44$ and $44$. The exact minimum within the one-peak class remains open. [Upper witness verification](../radial/README.md#upper-witnesses-and-distance-from-monotonicity)

## Replay

Run the following with Python's standard library from this directory.

```bash
python -S -B verify.py certificates.json --threshold 0.381054
python -S -B controls.py
```

The first command verifies all ten rational matrices, then checks the exact mode cover. The controls exercise the geometric transfer on off-grid step profiles, independently enumerate small clique numbers, and reject a raised bound. Numerical semidefinite programs proposed the weights. Replay checks the frozen rational certificates without a numerical solver. [Executable verifier](verify.py) · [Replay record](../verification.json) · [File hashes](../receipt.json)

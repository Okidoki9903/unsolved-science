# Recovering diagonal slack in a continuum minimum-overlap certificate

For every measurable $f:[0,2]\to[0,1]$ of integral one, set $g=1-f$ on this interval, extend $f,g$ by zero and put $C(t)=\int_{\mathbb R}f(x)g(x+t)\,dx$. The following calculation gives

$$
\sup_t C(t)\ \ge\ 0.380635346125643403.
$$

It uses all 17 leaves of the published certificate of J. P. Samar. His exact 35-decimal lower floor is $0.38063502505212322447470830770649724$. The increase is approximately $3.21\cdot10^{-7}$. The argument below retains two positive terms discarded when deriving each original leaf bound. No symmetry of $f$ is assumed. This is a bound for the original continuum problem. The exact value remains open. The comparator is the n=500 certificate in Samar’s release v2.7.0, checked on 2 December 2026. [Published lower-bound certificate](https://github.com/jsamar/erdos-min-overlap-record/tree/3930d3ab82189a9cb525a9bc300035c54a43a069/c1b_lower_n500_v3)

The signed overlap inequalities also give a quantitative bound on the length of the set of shifts where a near-optimal profile has overlap close to its maximum. [Near-maximum shifts](level_sets/README.md)

For a balanced partition $A,B$ of $1,\dots,2N$, put $D_k=\#\{i\in A:i+k\in B\}$, taking $D_k=0$ outside the board. Its normalized indicator $f$ equals one on the cells $[(i-1)/N,i/N)$ with $i\in A$. The other cells give $g$. At lag $(k+t)/N$ with integer $k$ and $0\le t\le1$, a point in cell $i$ lands in cell $i+k$ for a length $(1-t)/N$ and in cell $i+k+1$ for a length $t/N$. Thus

$$
C((k+t)/N)=\frac{(1-t)D_k+tD_{k+1}}{N},\qquad
N\sup_s C(s)=\max_{k\in\mathbb Z}D_k .
$$

In particular $D_0=0$ and both signs of $k$ are covered. Taking the minimum over all balanced partitions and using integrality gives $M(N)\ge\lceil0.380635346125643403N\rceil$ for every $N\ge1$, and $\liminf M(N)/N\ge0.380635346125643403$. Translating the profiles between $[0,2]$ and $[-1,1]$ preserves all signed overlap values. [Minimum-overlap formulation](https://arxiv.org/abs/2201.05704)

## The published input

Write $\Omega=\sup C$, $\Delta=2/n$, $T_\Delta(x)=(1-|x|/\Delta)_+/\Delta$, and $S_j=(T_\Delta*C)(j\Delta)$. A leaf of Samar's certificate supplies signed weights $\mu_j$, nonnegative numbers $\lambda_i,\alpha$, and a rational floor $L$. Set

$$
\Phi=\sum_{j=-n}^n\mu_j S_j,\quad
N=\sum_{j=-n}^n I_j\max(\mu_j,0),\qquad
I_j=1\ \ (|j|<n),\quad I_{\pm n}=\tfrac12 .
$$

Here $0\le S_j\le I_j\Omega$, since $C$ vanishes outside $[-2,2]$. For $u$ uniform on $[0,1]$ take the cells $[(i-u)\Delta,(i+1-u)\Delta]$, $0\le i\le n$. Let $c_i$ be their length inside $[0,2]$ divided by $\Delta$, and $Z_i$ the integral of $z=f-g$ there divided by $\Delta$. Put $B_0=Z_0+Z_n,\ B_i=Z_i$ for $1\le i<n$, and $Q=\sum_{i=0}^{n-1} B_i^2$. Thus $|Z_i|\le c_i$, $\sum_i Z_i=0$. The source's expectation identity, at lag zero, is

$$
\sum_{i=0}^n\mathbb E(c_i^2-Z_i^2)=(4/\Delta)S_0=2n S_0.
\tag{1}
$$

Indeed $(c_i+Z_i)/2,(c_i-Z_i)/2$ are the cell integrals of $f,g$ divided by $\Delta$. Two points a distance $x$ apart have probability $(1-|x|/\Delta)_+$ of lying in the same random cell. This proves (1), including the boundary cells.

The source uses $H=\sum_{i=0}^n[-2(2i+1-n)/n^2]Z_i$, with mean $h=-\int_0^2(x-1)z(x)\,dx$. Its variance bound is $\mathbb E H^2+b\mathbb E Q\le h^2+V$, with $0\le b\le 4/(\pi^2n^3)$, $V\ge 4/(\pi^2n^2)$. If this upper bound can be reduced by $G\ge0$, keeping the very same $b,V$, the source's signed inequality gives

$$
4\Phi\ge 4NL+\alpha G+
\sum_{i=0}^n\lambda_i\mathbb E(c_i^2-Z_i^2)
\ \ge\ 4NL+\alpha G+2n\min_i\lambda_i\, S_0 .
\tag{2}
$$

In the published checker, the positive-semidefinite polynomial adds $+\sum\lambda_i Z_i^2+\alpha H^2+\alpha bQ$. Rearranging subtracts these terms. Its scalar lower bound subtracts the larger quantities $\sum\lambda_i\mathbb E c_i^2$ and $\alpha (h^2+V)$, so both recoveries have the positive signs in (2). Its concave quadratic in $h$ is bounded below by its smaller endpoint. Since $|h|\le\int_0^2|x-1|\,dx=1$, reflection changes any negative $h$ to a point in $[0,1]$ and reverses the signed shifts, preserving the peak. The 17 certified closed intervals cover this range. The companion bridge note derives the expectation, matrix and endpoint steps. [Pinned certificate, code and attribution](https://github.com/jsamar/erdos-min-overlap-record/tree/3930d3ab82189a9cb525a9bc300035c54a43a069/c1b_lower_n500_v3) · [Derivation from the source matrix](source-proof.md)

### The binding matrix has a positive margin

On leaf 0 only, set $\eta=1835451035/2^{63}$. From the published parameters subtract $\eta$ from $\gamma_0$, $\gamma_2$ and every $\lambda_i$. All modified values are represented exactly by binary floating-point numbers, which the verifier checks as an equality of rational numbers. These operations subtract $\eta$ from each diagonal entry of the quadratic-form matrix on $(1,\delta,Z_0,\ldots,Z_n)$. Every off-diagonal entry stays the same. The original published verification routine certifies the resulting matrix as positive definite by its exact integer residual test, and all modified $\lambda_i$ are nonnegative.

The published scalar cost falls by

$$
\eta\left(1+\mathbb E\delta^2+\sum_i\mathbb E c_i^2\right)
=\eta(1+1/12+n-1/3)=\eta(n+3/4).
$$

Thus on leaf 0 we use the lower floor $L'=L+\eta(n+3/4)/(4N)$ and the modified $\lambda_i$ everywhere below. The verifier also checks $L'$ directly against the exact endpoint floor returned for this matrix. The remaining leaves retain their original coefficients. Equation (2) applies to each resulting leaf with its corresponding $L$ and $\lambda_i$.

## A sharp inequality connecting lags to the diagonal

For $s\ge0$ put $D(s)=C(s)+C(-s)$. For $s+t\le2$ and $0\le x\le2-s-t$, independently draw three Bernoulli variables with success probabilities $f(x),f(x+s),f(x+s+t)$. The probability that the first and last differ is at most the sum of the two adjacent disagreement probabilities. Integration and extension of the two right-hand integration domains yields $D(s+t)\le D(s)+D(t)$. For $s+t\ge2$ the left side vanishes. This also covers repeated points, using independent draws with the same probability.

Take $X,Y$ independent uniform on $[0,\Delta]$. Then $j\Delta+X-Y$ is nonnegative for $j\ge1$ and its expected disagreement is $S_j+S_{-j}$. Split $j\Delta+X-Y$ as $j-1$ intervals of length $\Delta$ followed by $U+V$, with $U=\Delta-Y,\ V=X$. In each full interval, two independent uniform points give three consecutive spacings. Each spacing has density $2T_\Delta(t)$ on $0\le t\le\Delta$. Finally

$$
 U+V=\min(U,V)+\min(U,V)+|U-V|.
$$

Each of these three terms also has that density. Subadditivity thus bounds the expected total disagreement by $3j$ times $\int_0^\Delta 2T_\Delta(t)D(t)\,dt=2S_0$. Therefore

$$
                  S_j+S_{-j}\le 6jS_0.                    \tag{3}
$$

For $f=\mathbf1_{[0,1]}$ one has $D(t)=t$ for $0\le t\le1$, so equality holds whenever $(j+1)\Delta\le1$.

## A second recovery in the moment estimate

This contribution is smaller than (3). Assume $\Omega\le U=381/1000$, and rescale the physical spin to $a(x)=z(\Delta x)$ on a circle of circumference $n$. This periodic extension is used only for the next variance calculation. For a fixed offset $u$, take a uniform cell index $i\in\{0,\dots,n-1\}$ and an independent within-cell coordinate $v\in[0,1]$. The variable $X=a(i-u+v)$ has zero mean, $|X|\le1$. Its two conditional means are $B=B_i(u)$ and $P=n^{-1}\sum_i a(i-u+v)$. Both are centered, and they are independent at fixed $u$. Let $p=\mathbb E_v P^2$, which is independent of $u$ by periodicity, and $q_u=n^{-1}\sum B_i^2$.

For $R=X-P-B$, orthogonality gives $\mathbb ER^2=\mathbb EX^2-p-q_u$. Put $d=1-p-q_u\ge0$. Independence and centering yield $\mathbb E[(1-(P+B)^2)PB]=-2pq_u$. Using $1-(P+B)^2=1-X^2+2XR-R^2$, the terms $1-X^2$ and $R^2$ contribute at most $1-\mathbb E X^2+\mathbb E R^2=d$ in absolute value after multiplication by $PB$. For the other term, $|X|\le1$ and Cauchy–Schwarz give $2|\mathbb E[XRPB]|\le2\sqrt{d\,p q_u}$. Therefore

$$
 2pq_u\le d+2\sqrt{d\,p q_u}.
$$

If $p q_u>0$ and $d<pq_u/2$, the right side is less than $(1/2+\sqrt2)p q_u<2pq_u$, a contradiction. The conclusion $d\ge p q_u/2$ holds also when $pq_u=0$. Averaging in $u$ and writing $q=\mathbb E Q/n$ gives

$$
  1-p-q\ge pq/2,\qquad 1-p-q\ge (1-q)q/(2+q).            \tag{4}
$$

Since $\mathbb E\sum c_i^2=n-1/3$, (1) gives $\mathbb E\sum Z_i^2\ge n-1/3-2nU$. The two ends satisfy $2\mathbb E Z_0 Z_n\ge-2\mathbb E[u(1-u)]=-1/3$, so $q\ge q_0=1-2U-2/(3n)$. All source leaves satisfy $nq_0>4$.

Set $A(x)=\int_x^{x+1}a(w)\,dw$. This periodic sliding mean is 2-Lipschitz, has mean zero, and $\int_0^n A^2=nq$. The integrals of its positive and negative parts are equal and each is at least $nq/2>2$. There is a zero $x_0$. The complement of the circular open interval of radius one around $x_0$ is connected. If it contained no zero, $A$ would have a fixed sign on it, and the opposite part could have integral at most 2, a contradiction. There are therefore two zeros separated by circular distance at least one. Within distance $t\le1/2$ of either zero one has $1-A^2\ge1-4t^2$. Their disjoint neighborhoods each contribute at least $2/3$ to $\int(1-A^2)$. Hence

$$
       1-q\ge4/(3n),\qquad 2n S_0=n(1-q)-1/3+2\mathbb E Z_0Z_n\ge2/3.   \tag{5}
$$

In the source, $H$ is absolutely continuous and 1-periodic in $u$, and $H'=-(4/n)n^{-1}\sum_i a(i-u)$ almost everywhere, by differentiation of translated cell integrals. Thus the period-one Poincaré inequality gives $\mathrm{Var}(H)\le4p/(\pi^2 n^2)$. Combining (4), (5), and $\pi^2<10$, the published moment inequality can be decreased by

$$
 G=\frac{2}{5n^2}\frac{q_0}{2+q_0}\frac{4}{3n}.
\tag{6}
$$

## Exact leaf combination

For any threshold $\theta\ge0$, the first inequality of (2) permits retaining $2n\theta S_0-E_\theta$, where $E_\theta=\sum_i(\theta-\lambda_i)_+\mathbb E c_i^2$. Indeed the individual deficit $D_i=\mathbb E(c_i^2-Z_i^2)$ lies in $[0,\mathbb E c_i^2]$ and $\sum D_i=2nS_0$. Here $\mathbb E c_i^2=1$ in the interior and $1/3$ at either end. At $\theta=\min_i\lambda_i$, the penalty vanishes and the preceding display (2) is recovered.

Let $b_0=n\theta/2+\max(0,-\mu_0)$. For $1\le j<n$ choose $0\le x_j\le\max(0,\min(\mu_j,\mu_{-j}))$ with $r=b_0-\sum6jx_j\ge0$. At lag zero a negative $\mu_0$ contributes precisely $-\mu_0 S_0$ to $N\Omega-\Phi$. For each chosen pair the contribution is at least $x_j(2\Omega-6jS_0)$ by (3). Every unused term contributes nonnegative slack. Inserting these inequalities into (2) gives

$$
 (N-2\sum x_j)\Omega\ \ge\ NL+(\alpha G-E_\theta)/4+r S_0
 \ \ge\ NL+(\alpha G-E_\theta)/4+r/(3n).
\tag{7}
$$

The denominator is checked positive. To construct the witnesses we tried each published $\lambda_i$ as threshold and spent the budget $b_0$ on the smallest available lag first. The verifier checks each supplied threshold, pair weight and budget directly. It clips the result of (7) at $U$ to allow the other branch $\Omega>U$, then retains whichever bound is larger between this value and the published $L$. The bottleneck is leaf 0 ($n=500$), where only lags through 8 are used. All weights and endpoints are treated as exact rational numbers, including the exact binary values used by the original program when reading JSON decimals.

## Offline replay

From this artifact directory, run Python 3.11 or newer. The two commands use only the standard library and can be run from any directory with the corresponding absolute script paths.

~~~bash
python -I -O -B verify.py
python -I -O -B check_examples.py
~~~

The first command checks the pinned source bytes, runs the original exact matrix and interval verification on every leaf, checks the additional shifted matrix at the binding leaf, and verifies the new rational inequalities against [the 17 witnesses](leaves.json). It also runs the original 16 negative-control groups and six rejection tests, including changed source bytes, an oversized pair weight and a doubled matrix gain. The second command integrates the overlaps of 16 explicit binary and fractional step profiles exactly. Its 168 signed-lag pairs include equality in (3). It also checks the finite corollary at all one-third grid points for all 98 balanced words of orders one through four. The matrix check builds a trial Cholesky factor and proves positivity by an exact integer residual comparison. The remaining bound calculations use rational arithmetic.

### Lean verification of the finite algebra

[FiniteDual.lean](FiniteDual.lean) uses Lean's standard library. Theorems `directedTriangle` and `directedChain` prove the directed Bernoulli inequality and its finite chain form. Theorems `thresholdDiagonal`, `signedSlackSum` and `finiteRecombination` prove the finite algebra of (7) in an ordered ring, given the source inequality, lag caps and central-overlap bound. The theorem `extractBound` checks the final positive-denominator inference. The continuum expectations, matrix estimates and numerical leaf bounds have the written proofs and exact Python replays above. With the repository's Lean 4.36.0 pin, run the following command from its root.

~~~bash
python tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/MATH-10332/artifacts/flash631-continuum-lower/FiniteDual.lean
~~~

## Sources and attribution

The lower certificate and its checker were published by J. P. Samar. Samar credits Sonny for the random-offset moment method and leaves 2–16. The compressed certificate expands to the original bytes. Both derivative proof and witness files are identified separately from these source files. Kirschenman's earlier certificate uses centroid and Fourier-moment intervals with a bathtub bound. [Samar’s published matrix certificate](https://github.com/jsamar/erdos-min-overlap-record/tree/3930d3ab82189a9cb525a9bc300035c54a43a069/c1b_lower_n500_v3) · [Sonny’s first deposit](https://doi.org/10.5281/zenodo.24592093) · [Sonny’s later deposit](https://doi.org/10.5281/zenodo.24658044) · [Kirschenman’s certificate](https://github.com/willk30/optimization-certificates/tree/c1ead4cfdde623a57d3a60f8b8abe56337095927/c1b-lower) · [Source hashes and licenses](source/NOTICE.md)

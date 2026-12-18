# The averaged prefactor for matching evolutionary-tree shapes

Let $p_n(T)$ be the probability of shape $T$ in the discrete critical beta-splitting tree on $n$ leaves. Use one convention consistently, either retaining child order or forgetting it. Ignore labels and edge lengths. Put $S_s(n)=\sum_T p_n(T)^s$ and $\rho_s=\lim_{n\to\infty}S_s(n)^{1/n}$. For integer $s\ge2$, $S_s(n)$ is the probability that $s$ independent trees all have the same shape. All logarithms below are natural.

For every fixed real $s\ge1$,

$$\sum_{n\le N}\frac{S_s(n)}{n^s\rho_s^n}\ \sim\ c_s(\log N)^s,
\qquad c_s=\begin{cases}1&\text{unordered},\\2^{s-1}&\text{ordered}.\end{cases}$$

For two unordered trees this determines the prefactor **in logarithmic average**. The weighted average of $S_2(n)/(n\log n\,\rho_2^n)$, with weights $(\log n)/n$ for $2\le n\le N$, tends to 2. For ordered trees it tends to 4. The statement is unconditional. A pointwise equivalent for the individual probabilities remains open. The proof also applies on any interval $N^u<n\le N^v$ for fixed $0<u<v$, by subtracting the two cumulative equivalents.

Aldous and Janson pose the two-tree question in §4.6. Upstream PR #2311 supplies the unordered recurrence and the existence of the exponential rate. A prior fork result bounds that rate and identifies the only possible prefactor **assuming** a pointwise power-log equivalent exists. The new step proves a cumulative equivalent at the critical radius without a regularity or prefactor hypothesis. The proof handles the equal-child correction directly and needs no bound on the most likely shape. [Original survey](https://arxiv.org/html/2303.02529v3#S4.SS6) · [Upstream PR #2311](https://github.com/Okidoki9903/unsolved-science/pull/2311) · [Previous conditional prefactor theorem](https://github.com/RickyDash/unsolved-science/blob/555f6de887925fad36a4e7e0dabc18b05538266a/submissions/solutions/ARXB-30006/artifacts/rickydash-shape-collision-rate/proof.md) · [Ordered collision recurrence](https://github.com/RickyDash/unsolved-science/blob/11b6119297a12e497fa1203a66403fb0b37340eb/submissions/solutions/ARXB-30006/artifacts/rickydash-largest-repeated-clade/proof.md)

A further theorem proves the same averaged prefactors on every fixed leaf-count residue class. It establishes uniform cancellation for complex phases on arcs separated from 1. The positive cumulative estimate above supplies the normalization for that argument. [Arithmetic equidistribution proof](./fourier.md)

The ordinary generating function of the matching probabilities has exactly one singular point on its circle of convergence. This holds for both child-order conventions and every fixed real moment order at least one. The proof also shows that even the most probable individual shape contributes an exponentially vanishing fraction of each finite moment. [Dominant singularity and maximum-shape proof](./continuation.md)

## 1. The collision recurrence

A size-$n$ clade has an ordered split of sizes $i,n-i$ with probability $q(n,i)=n/[2H_{n-1}i(n-i)]$, where $H_j=\sum_{k=1}^j1/k$. The two descendants are independent. For either convention and $s\ge1$, gluing at a prescribed split gives $S_s(i+j)\ge q(i+j,i)^s S_s(i)S_s(j)$. Forgetting orientations can only increase a sum of $s$th powers when equal atoms are combined. Thus $-\log S_s(n)$ is subadditive up to the nondecreasing error $s\log(2nH_{n-1})$. This error is summable with weights $n^{-2}$, so the de Bruijn–Erdős nearly subadditive lemma gives the displayed rate limit. Also $4^{-(s-1)n}\le S_s(n)\le1$ by the bound $4^n$ on the number of plane shapes and convexity. In particular $\rho_s>0$. [Nearly subadditive sequences](https://arxiv.org/abs/1810.11723)

Normalize $a_n=S_s(n)/(c_s n^s\rho_s^n)$ and let $P_N=\sum_{n\le N}a_n$. The power series with coefficients $a_n$ has radius one. For $n\ge2$,

$$2H_{n-1}^s a_n=\sum_{i+j=n}a_i a_j-e_n,\quad e_{2m+1}=0,\quad 0\le e_{2m}\le\alpha a_m^2,\quad 0\le\alpha<1.\tag{1}$$

All convolution indices start at one. In the ordered case $e_n=0$ and the factor $2^{s-1}$ in $c_s$ gives (1). In the unordered case take $\alpha=1-2^{1-s}$. For an equal size split, a pair of different child shapes permits two placements, and identical shapes permit one. Summing their $s$th powers gives $e_{2m}=\alpha S_{2s}(m)/(m^{2s}\rho_s^{2m})$. The inequality follows from $\sum p^{2s}\le (\sum p^s)^2$. These formulas use only powers of positive probabilities and hold for real $s$. Below, (1), the unit radius, and nonnegativity are the only inputs.

## 2. Two finite inequalities

Summing (1) through $2N$ counts every pair of indices at most $N$. Since $\sum_{i\le N}a_i^2\le P_N^2$,

$$2 H_{2N}^s P_{2N}\ge(1-\alpha)P_N^2.\tag{2}$$

Write $Y_N=P_N/H_N^s$. The bound $H_{2N}\le 2H_N$ gives $Y_{2N}\ge Y_N^2/K$, with $K=2^{1+2s}/(1-\alpha)$. If $Y_N>K$, iteration gives $Y_{2^jN}\ge K(Y_N/K)^{2^j}$. The corresponding block sums grow exponentially in their index, contradicting $\limsup P_m^{1/m}=1$. Hence $P_N\le K H_N^s$ for all $N$.

For the other direction set $P(z)=\sum_{i\le N}a_i z^i$ and $R(z)=\sum_{i,j\le N,\ i+j>N}a_i a_j z^{i+j}$. The unit radius implies

$$ H_N^s\le P_N+\sqrt{R(1)}\le P_N+\sqrt{P_N^2-P_{\lfloor N/2\rfloor}^2}.\tag{3}$$

Indeed, if the first inequality failed, the strict inequality would persist at some real $z>1$ by continuity of the two finite polynomials. Put $y=H_N^s-P(z)>0$. Then $R(z)+2P(z)y+y^2<2H_N^s y$. The tail sums $T_j=\sum_{N<i\le j}a_i z^i$ start at zero. For $j>N$, summing the upper bound in (1) and using that all parents have indices at most $j-1$ gives $2H_N^sT_j\le R(z)+2P(z)T_{j-1}+T_{j-1}^2$. Induction gives $T_j\le y$. The infinite series would converge at $z>1$. This proves (3), including its second inequality since pairs with both indices at most $\lfloor N/2\rfloor$ never enter $R$.

## 3. The scaling limit has no atoms

For $t\to\infty$ introduce the locally finite measure $\mu_t=t^{-s}\sum_n a_n\delta_{\log n/t}$. From (2), $\mu_t([0,x])\le K(x+1/t)^s$. Along every sequence $t\to\infty$ we can therefore extract a vaguely convergent subsequence with limit $\mu$. Its distribution function $b(x)=\mu([0,x])$ satisfies $b(0)=0$ by applying the bound on a slightly larger interval and sending its right endpoint to zero. At every continuity point $x>0$, choose $N=\lfloor e^{tx}\rfloor$. The indices $N$ and $\lfloor N/2\rfloor$ have the same limiting logarithmic coordinate $x$. Dividing (3) by $t^s$ gives $b(x)\ge x^s$. Approaching from below through continuity points gives $b(x-)\ge x^s$ for every $x>0$.

Under this scaling a convolution pair $(i,j)$ is sent to $\log(i+j)/t$, at distance at most $(\log2)/t$ from $\max(\log i/t,\log j/t)$. Its limiting cumulative mass at $x$ is therefore $b(x)^2$, the cumulative function of the maximum under $\mu\otimes\mu$. More formally, on continuous compactly supported tests the product measures converge on compact rectangles, and the shift of size $(\log2)/t$ changes the integral by a vanishing modulus of continuity. The measures are uniformly bounded on those rectangles by (2). The harmonic weight on the left in (1) converges to $x^s$ uniformly on compact sets of the scaled coordinates, since $|H_{n-1}-\log n|\le1$ for $n\ge1$ with $H_0=0$.

To retain the sign and size of the identical-child correction, lift it to a diagonal measure $\beta_t=t^{-2s}\sum_m e_{2m}\delta_{(\log m/t,\log m/t)}$. It is dominated by $\alpha\mu_t\otimes\mu_t$. Every further subsequential limit is supported on the diagonal and dominated by $\alpha\mu\otimes\mu$. Project to the first coordinate to get $d$. The discarded shift $(\log2)/t$ again disappears on continuous compactly supported tests. The product measure on a diagonal has mass only at identical pairs of atoms. Thus $d$ is concentrated on the atoms of $\mu$ and $d(\{x\})\le\alpha\mu(\{x\})^2$. Passing (1) to the limit as an equality of measures gives for all $x\ge0$

$$b(x)^2=2\int_{[0,x]}y^s\,d\mu(y)+d([0,x]).\tag{4}$$

If $J=\mu(\{x\})>0$, taking the jump in (4) yields $2b(x-)J+J^2=2x^sJ+d(\{x\})\le2x^sJ+\alpha J^2$. Since $b(x-)\ge x^s$ and $\alpha<1$, this is impossible. There is no atom at zero either. It follows that $d=0$ and $b$ is continuous.

## 4. Identification of the limit

The Stieltjes chain rule for continuous nondecreasing $b$ gives $d(b^2)=2b\,db$. Equation (4) therefore gives $(b(x)-x^s)\,db(x)=0$. We already have $b(x)\ge x^s$. On any open component of $\{x:b(x)>x^s\}$ the measure $db$ must vanish, so $b$ would be constant there. By continuity its value at the left endpoint $u$ is $u^s$, also when $u=0$. That constant is strictly smaller than $x^s$ for $x>u$, a contradiction. Thus $b(x)=x^s$. All subsequences have the same limit, so evaluating at $x=1$ proves $P_N\sim(\log N)^s$.

The equivalent also gives the critical generating-function singularity. For $z\uparrow1$,

$$\sum_{n\ge1}\frac{S_s(n)z^n}{n^s\rho_s^n}\sim c_s\left(\log\frac1{1-z}\right)^s.$$

Write $z=e^{-h}$ and integrate the partial sums against $h e^{-hx}\,dx$. After $y=h x$, the integrand divided by $(\log(1/h))^s$ converges at each $y>0$ to $c_s e^{-y}$. The coarse bound after (2) dominates it for all sufficiently small $h$ by a constant times $e^{-y}(1+\log^+y)^s$. For $s=2$ the logarithmic average stated at the beginning follows from $\sum_{2\le n\le N}(\log n)/n\sim\tfrac12(\log N)^2$.

## 5. A finite certificate for three matching unordered trees

As an application of the two finite inequalities, the three-tree exponential rate satisfies

$$0.1926 < \rho_3 < 0.1933.$$

Normalize at a rational trial rate $r$ in place of $\rho_3$. The power-series radius then equals $r/\rho_3$. A strict upper-bootstrap inequality at $N$ gives convergence at some $z>1$, so $\rho_3<r$. For a lower certificate, $H_{2m}\le H_m+1$ yields $Y_{2m}\ge Y_m^2/K_N$ for every $m\ge N$, where $K_N=2(1+1/H_N)^{2s}/(1-\alpha)$. A strict $Y_N>K_N$ implies a radius below one, so $\rho_3>r$.

The standard-library script `check.py` uses $N=2048$, $s=3$ and $\alpha=3/4$. At $r=0.1926$ it certifies $Y_N\ge21.631$ and $K_N\le15.954$. At $r=0.1933$ it certifies $H_N^3-P_N\ge122.158$ and $(H_N^3-P_N)^2-R(1)\ge7779.206$. The first 48 leaves use exact rational arithmetic and the remaining coefficients use integer multiples of $10^{-18}$, with outward rounding of each positive operation. For the center of the split sum the code keeps at least a quarter and at most all of its mass. The first eight subsequent enclosures are compared directly to the exact recurrence. The seed extends the moment calculation already used for the two-tree certificate.

To reproduce from this directory, run `python check.py > replay.json` followed by `cmp replay.json checks.json`. The program independently enumerates the full ordered tree law up to nine leaves, forgets the orientations to obtain the unordered law, and checks 90 integer moments and 16 fractional-order identities. At $s=1$ the cumulative sum equals $H_N$ exactly in both conventions, providing a separate normalization check. `Prefix.lean` proves the rational tail induction, its dyadic growth counterpart and the ordered-ring contradiction excluding a positive limiting jump. Run the command below from the repository root with Lean 4.36.0 on `PATH`.

```sh
python tools/lean_check.py --require-compile --require-kernel-recheck \
  submissions/solutions/ARXB-30006/artifacts/rickydash-averaged-collision-prefactor/Prefix.lean
```

The compactness and measure arguments are written proofs. Numerical extrapolation of the unknown critical rate plays no part in them.

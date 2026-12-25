# Decorated triangular snakes at every sufficiently large order

The order $N$ counts triangular blocks. Degree counts incident graph edges. The estimates below count pairwise nonisomorphic **unlabelled graphs**. Each graph has a graceful labeling for $N\equiv0,1\bmod4$ and an almost graceful labeling for $N\equiv2,3\bmod4$. In the latter case the vertex labels lie in $[0,3N+1]$ with $3N$ omitted, and the edge differences are $[1,3N-1]\cup\{3N+1\}$.

* At every $N\ge18,496$, there are at least $3^{\sqrt N/204}$ such graphs, each with at least $\sqrt N/136$ cut vertices and maximum degree at most $310\sqrt N$.
* For each $\varepsilon>0$, at every sufficiently large $N$, there are at least $\exp(N^{1-\varepsilon})$ such graphs, each with at least $N^{1-\varepsilon}$ cut vertices and maximum degree at most $N^\varepsilon$. The threshold in this second assertion depends on $\varepsilon$.

## Changing the order by adding root triangles

Take a gracefully labeled triangular snake with $n\ge4$ blocks, $n\equiv0,1\bmod4$, rooted at zero. Such a labeling exists by Moulton's theorem. Choose $k\ge8$, $k\equiv0,1\bmod4$, and put $s=3k$ and $t=6k+1$. Use the ordinary signed-offset construction with its local switches, omitting its original cap. Its $tn$ blocks have the edge differences $[s+1,3tn+s]$ exactly once. All nonroot vertex labels lie in this interval. At each nonroot vertex of the old cut-vertex path one can move zero, one or two groups of three petals, independently. The switches preserve the label set and every triangle's edge differences. [Ordinary fan inflation](README.md#base-inflation-and-the-cap) · [Local switches](LOCAL-TRADES.md) · [Moulton, *Graceful labelings of triangular snakes*](https://combinatorialpress.com/ars/vol28/)

Let $B\ge0$, $B\equiv0,1\bmod4$, and $k\ge7B+1$. Put
$$r=3B,\qquad L=k-B,\qquad T=3(tn+k),\qquad N=tn+k+2B.$$

An ordinary Langford pairing of order $L$ and defect $r+1$ gives pairs $p<q$ partitioning $[1,2L]$ with gaps $[r+1,r+L]$. Indeed $L\ge2r+1$. If $B\equiv0\bmod4$, the defect is odd and $L\equiv0,1\bmod4$. If $B\equiv1\bmod4$, the defect is even and $L\equiv3,0\bmod4$. Attach at zero the triangles $(0,r+L+p,r+L+q)$. Their radial differences fill $[r+L+1,r+3L]$. Together with their gaps this gives $[r+1,3k]$. All nonzero vertex labels are at most $s$. [Simpson, *Langford sequences: perfect and hooked*](https://www.sciencedirect.com/science/article/pii/0012365X83900080)

For $r>0$, take a Skolem pairing of order $r$, ordinary for $B\equiv0\bmod4$ and hooked for $B\equiv1\bmod4$. Attach $(0,T+a,T+b)$ for each pair $a<b$. These triangles contribute the gaps $[1,r]$ and the top $2r$ radial differences. In the ordinary case the latter are $[T+1,T+2r]$. In the hooked case replace $T+2r$ by $T+2r+1$. Since $T=3tn+s$ and $T+2r=3N$, the new vertices meet the old graph only at zero, and in the hooked case no vertex uses $3N$. For $r=0$ this entire step is empty. The two cap parts together add $L+r=k+2B$ bare root triangles. The base order $tn+k$ is congruent to $k$ or $3k+1$ modulo four according as $n\equiv0$ or $1$, so it is always ordinary. Adding $2B$ gives precisely the required type. [Skolem's ordinary pairing](https://doi.org/10.7146/math.scand.a-10490) · [O'Keefe's hooked pairing](https://doi.org/10.7146/math.scand.a-10624)

The root has incidence $t+k+2B$ if it was private in the base and $2t+k+2B$ if it was a base cut vertex. Every other old cut center has incidence $t+1-3j$, where $j=0,1,2$ counts the groups moved there. All other vertices have incidence at most two. Thus the root is the unique vertex of greatest incidence, and the two root cases are distinguished at $2t$ because $k+2B<t$. The $n-1$ old cut centers and their induced path can be recovered. Reading $j$ along the path recovers the choices up to path reversal. There are at least $n-2$ independent nonroot positions. This gives at least $3^{n-2}/2$ distinct graphs, whose maximum degree is at most $2(2t+k+2B)=26k+4+4B$.

## Explicit parameters for $N\ge18,496$

Take $n=4\lfloor\sqrt N/136\rfloor$. Then $n\ge4$, $\sqrt N/68\le n\le\sqrt N/34$ and $N\ge1156n^2$. Put $Q=6n+1$. Take $\delta=0$ for $N\equiv0,1\bmod4$ and $\delta=1$ otherwise. Choose the greatest $k\le(N-n)/Q$ congruent to $N-n-2\delta\bmod8$. Then $k\equiv0,1\bmod4$, $Q\equiv1\bmod8$, and
$$B=(N-n-Qk)/2\equiv\delta\bmod4,\qquad 0\le B<4Q=24n+4.$$

For $n\ge4$, $1156n^2-n-(176n+8)(6n+1)=100n^2-225n-8\ge0$. Thus $k\ge176n\ge7B+1$. We have $N=n+Qk+2B=tn+k+2B$ exactly. Also $k\le N/(6n)\le(68/6)\sqrt N$. Substitution gives $26k+4+4B\le310\sqrt N$. Finally $n-1\ge n/2$ and $3^{n-2}/2\ge3^{n/3}$ for $n\ge4$. For the latter inequality the smallest case reduces to $3^{2/3}\ge2$, which follows from $9\ge8$. This proves the explicit estimates.

## Small degree at every sufficiently large order

Fix $0<\alpha<1/2$ with $1/\alpha$ nonintegral, and write $K=N^\alpha$. Take the representative $k_0\in[0,7]$ of $N-2\delta\bmod8$. Scan $k=k_0+8j$ in $[K,2K]$, so the integer indices $j$ fill an interval of length asymptotic to $K/8$. Define
$$F_N(j)=\frac{N-k-2\delta}{8(6k+1)}
         =\frac{N+1/6-2\delta}{8(6k_0+48j+1)}-\frac1{48}.$$

We prove below that a positive proportion of the indices satisfy $0<\{F_N(j)\}<1/256$, where braces denote fractional part. Set $n=8\lfloor F_N(j)\rfloor$. It is a multiple of eight. Then
$$B=(N-k-(6k+1)n)/2=\delta+4(6k+1)\{F_N(j)\}$$
is an integer congruent to $\delta\bmod4$. For $k\ge24$, $B<1+(24k+4)/256\le(k-1)/7$. Moreover $n\ge N/(8k)$ for all sufficiently large $N$: use $k+2B\le9k/7\le N/8$ and $6k+1\le7k$. Thus $n\ge N^{1-\alpha}/16$ and $k\le2N^\alpha$. Given $\varepsilon>0$, choose $\alpha<\min(\varepsilon,1/2)$ as above. In the degree, cut-count and graph-count estimates, $N^{\varepsilon-\alpha}$ eventually absorbs every fixed constant.

### Why the reciprocal phases fill the unit interval

Write $e(x)=\exp(2\pi i x)$. It suffices to show that the average of $e(hF_N(j))$ tends to zero for every fixed nonzero integer $h$. This implies convergence of the averages of trigonometric polynomials to their constant coefficients. Uniform trigonometric approximation of continuous periodic functions gives the same assertion for such functions. A nonzero continuous nonnegative function supported inside $(0,1/256)$ then gives the required positive proportion.

Let $r=\lfloor1/\alpha\rfloor\ge2$. Write $\Delta_b H(x)=H(x+b)-H(x)$ for a fixed positive integer $b$. Apply $r-1$ such operators, at arbitrary fixed shifts $b_1,\ldots,b_{r-1}$, to $hF_N$, and call the result $G_N$. Its derivative is the integral of $(hF_N)^{(r)}(x+u_1+\cdots+u_{r-1})$ over the box $0\le u_i\le b_i$. Differentiating the displayed reciprocal gives a fixed nonzero constant times $(N+1/6-2\delta)/(6k_0+48x+1)^{r+1}$. Throughout the index interval, including the bounded shifts, $G_N'$ therefore has fixed sign, is monotone, and has magnitude bounded above and below by positive constants times $\lambda=N/K^{r+1}$. The constants may depend on $h,\alpha$ and the shifts, and are uniform in $N,k_0,\delta$.

Since $r<1/\alpha<r+1$, we have $\lambda\to0$ and $K\lambda\to\infty$. Replacing the sum of $e(G_N(j))$ by its integral over the union of unit intervals costs $O(K\lambda)$, by the derivative bound on each interval. Integration by parts bounds the integral by $O(1/\lambda)$: the boundary terms involve $1/G_N'$, and the integral of the absolute derivative of $1/G_N'$ equals its variation, also $O(1/\lambda)$ by monotonicity. The normalized sum is consequently $O(\lambda+1/(K\lambda))\to0$.

To remove the differences, extend complex numbers $z_j$ of magnitude at most one by zero outside the interval of length $J$. For each fixed positive integer $H$, apply Cauchy–Schwarz to $H\sum_jz_j=\sum_j\sum_{a=1}^H z_{j+a}$, then expand the square. Since at most $J+H$ outer terms are nonzero, this gives
$$\limsup_{J\to\infty}\left|\frac1J\sum_jz_j\right|^2
 \le\frac1H+\frac2H\sum_{b=1}^{H-1}(1-b/H)
 \limsup_{J\to\infty}\left|\frac1J\sum_j z_{j+b}\overline{z_j}\right|.$$
For $z_j=e(H_N(j))$, the correlation has phase $\Delta_bH_N(j)$, and removing a bounded number of endpoints changes the average by $O(1/J)$. We have proved vanishing for all sets of $r-1$ fixed shifts. Apply the inequality, then let $H\to\infty$, to obtain vanishing for all sets of $r-2$ shifts. Induction reaches the original phase $hF_N$ and proves the assertion for every sufficiently large integer order.

## Exact replay

Run `python -I -B check_additive_orders.py` in this directory. It checks 231,769 exact parameter choices and 270 complete labelings across all four order residues. The literal cases use both root types, four cap sizes and orders as large as 26,295. The checker recovers the old spine and tests the counts of possible degree signatures. The written arguments above prove the assertions for every large order. [Verification record](verification.json) · [Explicit subpolynomial rate](RATE.md)

The order-39 hooked pairing in the replay uses the first starts vector of the order-39 record from the earlier finite path inventory. All 39 entries were compared against the pinned source, and the replay verifies the positions and gaps directly. [Pinned path inventory from #3765](https://github.com/flash631/unsolved-science/blob/29818f417e005503f0ba082827612ee1aa9a8cdc/submissions/solutions/MATH-10213/artifacts/flash631-three-hubs/path-finite/path.json)

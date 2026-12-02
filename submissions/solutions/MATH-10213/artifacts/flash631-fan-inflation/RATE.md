# An explicit degree bound at every sufficiently large order

Use natural logarithms and put

$$L(N)=\exp\!\left(\frac{2\log N}{\log\log N}\right).$$

For every sufficiently large integer $N$, there are at least $\exp(N/L(N))$ pairwise nonisomorphic triangular cacti of order $N$ with the vertex labeling prescribed by Rosa. Each has maximum degree at most $L(N)$ and at least $N/L(N)$ cut vertices. These bounds give an explicit function of the order with an unspecified starting threshold.

## Choosing an admissible cap

The additive cap construction takes integers $n,k,B$ with

$$N=(6k+1)n+k+2B,\qquad n\equiv0,1\pmod4,\quad k\equiv0,1\pmod4,\quad
B\equiv0,1\pmod4,\quad 0\le7B+1\le k.$$

For $k\ge 8$ and $n\ge4$ it provides at least $3^{n-2}/2$ graphs. Their maximum degree is at most $2[2(6k+1)+k+2B]$ and each retains at least $n-1$ cut vertices. It suffices to find such parameters with $k$ small and $n$ large. [Additive cap construction](ADDITIVE.md)

Set $\delta=0$ for $N\equiv0,1\pmod4$ and $\delta=1$ otherwise. Let $c$ be the representative of $N-2\delta\pmod8$ in $\{0,\dots,7\}$. For an integer $j$ put $k=8j+c$ and

$$F(j)=\frac{N-k-2\delta}{8(6k+1)}
       =\frac{6N+1-12\delta}{2304(j+\gamma)}-\frac1{48},\qquad
       \gamma=\frac{6c+1}{48}.$$

If the fractional part $\{F(j)\}$ lies between $1/1000$ and $1/500$, put $n=8\lfloor F(j)\rfloor$ and $B=(N-k-(6k+1)n)/2$. These are integers and $B\equiv\delta\pmod4$ by the choice of $c$. In fact $B=\delta+4(6k+1)\{F(j)\}$, so $0\le7B+1\le k$ for all sufficiently large $k$. Also $k\equiv0,1\pmod4$.

## A short interval for the multiplier

Let $d=\lfloor\log\log N/(2\log 2)\rfloor$, $D=2^d$, and $K=N^{1/d}$. Consider the integers $j$ in $(K,2K]$. Their fractional parts $\{F(j)\}$ become uniformly distributed as $N$ tends to infinity. The following estimates prove this even when $N$ runs through every integer.

Fix a nonzero integer $a$. Apply the explicit derivative estimate of Arias de Reyna to $aF$ or $-aF$, choosing the sign that makes its $d$-th derivative positive. On the interval, that derivative in absolute value is

$$\frac{|a|(6N+1-12\delta)\,d!}{2304(j+\gamma)^{d+1}}.$$

Write $\lambda,\Lambda$ for its minimum and maximum, using the closed interval for the extrema. For large $N$, $d\ge3$ and $\lfloor K\rfloor>d$. As $\gamma$ is bounded and $K^d=N$, we have

$$\log(\Lambda/\lambda)=O(d),\qquad
\log\lambda=-\log K+O_a(d\log d),\qquad
\log\Lambda=-\log K+O_a(d\log d).$$

The cited estimate bounds the absolute exponential sum, divided by $K$, by 11 times the largest of three terms. Written in its notation with interval length $K$, they are

$$
\left(\frac{\Lambda}{\lambda K}\right)^{2/D},\qquad
\left(\frac{\Lambda^2}{\lambda}\right)^{1/(D-2)},\qquad
(\lambda K^d)^{-2/D}.
$$

Here $D\le\sqrt{\log N}$, $(\log K)/D\to\infty$, and $d\log d=o(\log K)$. The first two terms tend to zero since their inner logarithms are $-\log K+O_a(d\log d)$. For the last, $\log(\lambda K^d)=\log N-\log K+O_a(d\log d)$, which divided by $D$ tends to positive infinity. The constant 11 in the estimate is uniform in the growing derivative order. [J. Arias de Reyna, *Explicit van der Corput’s d-th derivative estimate*, opening theorem](https://arxiv.org/pdf/2407.02094#page=1)

Thus each fixed nonconstant Fourier mode has average tending to zero. One may apply this to a continuous periodic nonnegative function supported inside $(1/1000,1/500)$ with positive integral. Uniform approximation by trigonometric polynomials makes its average tend to that integral. In particular at least one admissible integer $j$ exists for each sufficiently large $N$.

For this choice $k=O(K)$ and $n$ is bounded below by a positive constant times $N/K$. Finally

$$\frac{\log K}{\log N/\log\log N}\longrightarrow 2\log 2<2.$$

Consequently $L(N)/K$ tends to infinity. The degree bound, cut count and graph count in the first paragraph follow from the additive cap. The same argument permits any fixed coefficient $A>\log 2$ in place of 2 by choosing $d=\lfloor b\log\log N/\log 2\rfloor$ with $\log 2/A<b<1$.

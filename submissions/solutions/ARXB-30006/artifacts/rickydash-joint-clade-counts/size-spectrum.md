# How many different clade sizes occur in one evolutionary tree?

In the discrete critical beta-splitting tree with $n$ leaves, let $N_{n,j}$ count clades with $j$ descendant leaves. Count internal clades including the root, so $2\le j\le n$ and $\sum_j N_{n,j}=n-1$. Write $D_n$ for the number of distinct represented sizes and $K_{n,k}$ for the number of sizes represented exactly $k\ge1$ times. Then, with natural logarithms,
$$
 \frac{D_n}{\sqrt{n\log n}}\longrightarrow \sqrt{3/\pi}=0.977205023805\ldots
 \quad\text{in every fixed }L^p,\quad 1\le p<\infty .
 \tag{1}
$$
Among the sizes observed in one random tree, the fraction occurring once tends to $1/2$, the fraction occurring twice tends to $1/8$ and the fraction occurring three times tends to $1/16$. The entire empirical distribution of multiplicities converges in total variation. These results are invariant under ordering of the children. Including the size of a leaf would add just one represented size.

The underlying survey asks about the joint behavior of the clade-size counts. Its fixed-size limits describe the frequency of a specified clade size, and the growing-size result in this PR describes finitely many rare sizes jointly. Here the observable counts how many of all the sizes appear anywhere in the same tree. Karlin's independent infinite-urn model and its secondary literature already give the same limiting *proportions* at regular-variation index $1/2$. The result here identifies the scale, constant and multiplicity law for dependent clades of a single critical beta-splitting tree. [Aldous and Janson, §4.8](https://arxiv.org/html/2303.02529v3#S4.SS8) · [Fixed-size tree theory](https://arxiv.org/html/2505.24821v3#S4) · [Growing-size proof](./growing-counts.md) · [Karlin](https://doi.org/10.1512/iumj.1968.17.17020) · [Gnedin, Hansen and Pitman, §10](https://doi.org/10.1214/07-PS092)

## The joint size and multiplicity distribution

Set $s=\sqrt{n\log n}$, $a=1/(2\zeta(2))=3/\pi^2$, and $\lambda(x)=a/x^2$. At scale $j/s=x$, the limiting density per unit of $s$ of sizes occurring $k$ times is
$$
 f_k(x)=e^{-\lambda(x)}\frac{\lambda(x)^k}{k!},\quad x>0.
 \tag{2}
$$
More precisely, for any bounded continuous test function $h$ on $(0,\infty)\times\{1,2,\ldots\}$, with the second coordinate discrete,
$$
 \frac1s\sum_{j:N_{n,j}>0} h(j/s,N_{n,j})
 \ \longrightarrow\ \sum_{k\ge1}\int_0^\infty h(x,k)f_k(x)\,dx
 \quad\text{in every fixed }L^p .
 \tag{3}
$$
The size density summed over $k$ is $1-\exp(-a/x^2)$. Its integral is $d=\sqrt{\pi a}$. The limit for $K_{n,k}/s$ is
$$
 d_k=\frac{\sqrt a\,\Gamma(k-\tfrac12)}{2k!},\qquad
 \pi_k=\frac{d_k}{d}=\frac{\binom{2k-2}{k-1}}{2k\,4^{k-1}} .
 \tag{4}
$$
The random probability vector $(K_{n,k}/D_n)_{k\ge1}$ converges to $(\pi_k)$ in $L^p$ of the total variation distance for every fixed finite $p$. In particular, given the tree, draw one represented size uniformly. Its limiting scaled size has density $(1-e^{-a/x^2})/d$. Conditional on multiplicity $k$ in the limiting law, the variable $a/x^2$ has the gamma distribution with shape $k-1/2$ and rate one. The limiting multiplicity tail beyond $m$ is $\binom{2m}{m}/4^m$. It has infinite mean, consistent with the finite average $(n-1)/D_n$ diverging in probability.

### Compact size intervals and the two tails

The moving-coordinate result gives total variation convergence to independent Poisson laws for any two distinct $j,k$ in $[\varepsilon s,Ls]$, $0<\varepsilon<L<\infty$, uniformly in the pair, with the exact means $M_{n,j}=\mathbb E N_{n,j}$. On that interval $M_{n,j}-a/(j/s)^2=o(1)$ uniformly. Indeed $M_{n,j}=nH_{j-1}/[\zeta(2)j(j-1)]+O(H_j/j)$ for $n\ge8j$ and $\log j/\log n\to1/2$ there. The covariance of any pair of bounded coordinate tests is consequently $o(1)$ uniformly: replace the joint distribution and its marginals by the independent laws. On dividing the sum of variances and covariances by $s^2$, the diagonal contributes $O(1/s)$ and the off-diagonal contributes $o(1)$. Riemann summation of the means gives (2) on the compact interval in $L^2$, separately for each $k$ and also for the indicator of presence. [Uniform two-size bound and mean, equations (1) and (4)](./growing-counts.md)

Sizes below $\varepsilon s$ contribute at most $\varepsilon s$ distinct values. For sizes above $K$, bound their number by the number $T_{n,K}$ of **all** clades larger than $K$. The split law gives $\mathbb E T_{n,K}\le nH_K/K-1$ when $1\le K<n$, and zero when $K\ge n$. This follows by induction with upper comparison $jH_K/K-1$ for $j>K$. After normalization by $s$, the expectation at $K=\lfloor Ls\rfloor$ has upper limit at most $1/(2L)$. This supplies $L^1$ convergence in (1) and (4) by letting $\varepsilon\downarrow0$, $L\uparrow\infty$. Substitution of $u=a/x^2$ gives the integrals in (4). Integration by parts gives $\int_0^\infty(1-e^{-a/x^2})\,dx=\sqrt{\pi a}$. Summing the positive densities shows $\sum_k d_k=d$. The successive differences of $\binom{2m}{m}/4^m$ give $\pi_k$ and the tail formula. [Large-clade expectation bound and proof](https://github.com/RickyDash/unsolved-science/blob/1ef3553aaea0b21f524929ca345b325608c668f0/submissions/solutions/ARXB-30006/artifacts/rickydash-largest-repeated-clade/occupation-moments.md)

Convergence of the total mass and of each multiplicity implies convergence of the entire vector $(K_{n,k}/s)$ in $L^1(\ell^1)$. For a finite cutoff $b$, the expected discarded mass tends to $d-\sum_{k\le b}d_k$, which tends to zero. The same truncation, followed by the two size-tail bounds, proves (3) in $L^1$. Division by $D_n/s\to d>0$ gives convergence in probability of the empirical proportions in total variation, and their distance is bounded by one.

### A finite tail bound and higher moments

Expose only components larger than $K$ until none remain. Each exposed split counts one unit of $T_{n,K}$. From any intermediate collection of components, the conditional expected number of remaining splits is at most $B=nH_K/K$ by the preceding expectation bound and conservation of leaf mass. After completing $u$ splits, conditional Markov gives $\Pr(T_{n,K}\ge u+\ell)\le\tfrac12\Pr(T_{n,K}\ge u)$ for $\ell=\lceil2B\rceil$. Equivalently, the sum of the next $\ell$ tail probabilities is $\le B\Pr(T_{n,K}\ge u)$, and each term is at least the last one. Iteration gives $\Pr(T_{n,K}\ge m\ell)\le2^{-m}$. Lean checks this tail-sum implication on all integer blocks. [Formal finite-tail lemma](./SizeSpectrum.lean)

For integer $2\le b\le n$ set $K=\lfloor b/2\rfloor$. Since $D_n\le K+T_{n,K}$, $K\ge b/3$, $\ell\le3B$ and $b-K\ge b/2$,
$$
 \Pr(D_n\ge b)\ \le\
 2\exp\!\left(-\frac{(\log 2)b^2}{18nH_n}\right).
 \tag{5}
$$
The uniform bound on $H_n/\log n$ for $n\ge2$ makes every fixed power of $D_n/s$ uniformly integrable. It upgrades the unweighted convergences above to all finite $L^p$, including the $\ell^1$ norm of the histogram error and (3). This is an upper tail bound at the scale of the total diversity. Subsequent bounds give standard deviation $n^{1/4+o(1)}$. Its exact logarithmic order and limiting distribution remain open. [Variance proof](./diversity-variance.md)

## A transition for powers of observed frequencies

Define $P_n(\beta)=\sum_{j:N_{n,j}>0}N_{n,j}^{\beta}$ for fixed $\beta\ge0$. Thus $P_n(0)=D_n$ and $P_n(1)=n-1$ exactly. These powers weight how often a given size occurs. Let $\phi_j=H_{j-1}/[\zeta(2)j(j-1)]$. The following convergences hold in $L^1$.
$$
\begin{aligned}
0\le\beta<\tfrac12:\quad&
 \frac{P_n(\beta)}{\sqrt{n\log n}}\longrightarrow\sum_{k\ge1} k^\beta d_k,\\[2pt]
\beta=\tfrac12:\quad&
 \frac{P_n(1/2)}{\sqrt n\,(\log n)^{3/2}}
       \longrightarrow\frac{1}{3\sqrt{2\zeta(2)}}=0.183776298473\ldots,\\[2pt]
\beta>\tfrac12:\quad&
 \frac{P_n(\beta)}{n^\beta}\longrightarrow\sum_{j\ge2}\phi_j^\beta.
\end{aligned}
\tag{6}
$$
For the first line one also has $L^1$ convergence in the weighted histogram norm $\sum_k k^\beta |K_{n,k}/s-d_k|$. For $0<\beta<1/2$, concavity and the uniform mean bound for $j\le\varepsilon s$ give $\mathbb E N_{n,j}^\beta\le C_\beta(s/j)^{2\beta}$. The normalized small-size sum is $O_\beta(\varepsilon^{1-2\beta})$. Above $Ls$ use $N^\beta\le N$ for integer counts $N$. On a compact size interval the expected contribution from counts exceeding $b$ is $O_{\varepsilon,L}(b^{\beta-1})$ per size, since the means are uniformly bounded. These estimates permit truncation in both variables. Formula (4) gives $\sum k^\beta d_k<\infty$ exactly when $\beta<1/2$ by the central binomial coefficient asymptotic.

For the critical case take $m=\lfloor s\rfloor$. For $2\le j\le m$ and all large $n$ the uniform variance bound is $\operatorname{Var}N_{n,j}\le C M_{n,j}$. This follows from the one-coordinate moving-size theorem for all sufficiently large $j$, with $n\ge8j$, and the established fixed-size variance limits for the finitely many small $j$. Thus $\mathbb E|\sqrt{N_{n,j}}-\sqrt{M_{n,j}}|\le\sqrt{\operatorname{Var}N_{n,j}/M_{n,j}}\le C'$. The mean residual bound allows replacement by $\sqrt{n\phi_j}$ with another bounded error per size. Larger sizes cost $O(s)$ in expectation by $T_{n,m}$. The deterministic main term is
$$
 \sqrt n\sum_{j=2}^m\sqrt{\phi_j}
 \sim \frac{2}{3\sqrt{\zeta(2)}}\sqrt n\,(\log m)^{3/2},
$$
by summing $\sqrt{\log j}/j$ and $\log m\sim(\log n)/2$. This proves the middle line without a joint limit for all small-size coordinates. [Moving-size variance and residual](./growing-counts.md) · [Fixed-size variance limits](./proof.md)

For $1/2<\beta<1$, at $j\le m$ one has $\mathbb E (N_{n,j}/n)^\beta\le C_\beta(H_j/j^2)^\beta$, a summable majorant. The remaining normalized expectation is at most $O(s/n^\beta)=o(1)$. Each fixed coordinate converges in probability to $\phi_j$ after division by $n$, with values bounded by one. Truncation proves the last line. For $\beta\ge1$, $(N_{n,j}/n)^\beta\le N_{n,j}/n$ and the tail expectation above any fixed $K$ is at most $H_K/K$. Fixed-coordinate convergence again suffices.

## Finite model values and replay

| Leaves | Expected distinct sizes | Expected sizes occurring once | Expected distinct sizes divided by $\sqrt{n\log n}$ |
|---:|---:|---:|---:|
| 32 | 13.566287 | 8.491978 | 1.288215 |
| 64 | 20.938698 | 12.601620 | 1.283427 |
| 128 | 31.709071 | 18.554150 | 1.272380 |
| 256 | 47.420517 | 27.174681 | 1.258602 |

At 64 leaves the variance of $D_n$ lies in [4.844354929900, 4.844354929901]. At 256 leaves the normalized expectation is still about 1.259, well above its limit 0.9772. Formula (1) gives no specified finite error at that host. The full output contains all 240 expected histogram cells, the variances at 32 and 64 leaves, 16 finite power sums and exact small-tree laws of $D_n$. For small trees it also computes the expectation of the within-tree singleton fraction, $\mathbb E(K_{n,1}/D_n)$. [Finite certificate](./results/size-spectrum.json)

For the primary calculation put $F_{s,j}(z)=\mathbb E z^{N_{s,j}}/s$. Below $j$ this is $1/s$, at $s=j$ it is $z/j$, and above $j$ the root recursion is $F_{s,j}=(2H_{s-1})^{-1}\sum_i F_{i,j} F_{s-i,j}$. Summing the resulting probability masses over $j$ gives the spectrum. The independent calculation counts marked subsets at their root split and recovers probabilities by binomial inversion. Pairwise avoidance in the first program and pairwise union in the second give the two variances. Unordered shape enumeration independently verifies the small-tree profile outputs. The first program uses 176-bit Arb arithmetic and the verifier uses 1,024 bits, with rational arithmetic for the small exact laws. [Primary program](./size_spectrum.py) · [Independent verifier](./verify_size_spectrum.py) · [Verification receipt](./results/size-spectrum-verification.json)

~~~sh
python -m pip install -r requirements.txt
python size_spectrum.py replay-spectrum.json
cmp replay-spectrum.json results/size-spectrum.json
python verify_size_spectrum.py replay-spectrum.json > replay-spectrum-check.json
cmp replay-spectrum-check.json results/size-spectrum-verification.json
lean -o SizeSpectrum.olean SizeSpectrum.lean
LEAN_PATH=. leanchecker SizeSpectrum
~~~

The analytic results use the written growing-coordinate and signed occupation bounds and await expert review. The fluctuation scale of $D_n$, whether its centered law has a Gaussian limit, and a finite onset for the limiting proportions remain open. The finite results use model trees.

A subsequent calculation gives the logarithmic corrections to the expected diversity and the entire expected multiplicity vector, with independently checked finite expectations through 1,024 leaves. [Expansion and finite comparisons](./diversity-correction.md)

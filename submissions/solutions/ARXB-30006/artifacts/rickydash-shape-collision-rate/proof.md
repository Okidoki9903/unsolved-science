# How often do two critical beta-splitting trees have the same shape?

For two independent critical beta-splitting trees with $n$ leaves, let $S_n$ be the probability that their rooted shapes coincide after forgetting leaf labels, edge lengths and left–right order. The exponential rate satisfies

$$
0.43175 \ \le\ \rho=\lim_{n\to\infty} S_n^{1/n}\ \le\ 0.43176.
$$

The bounds certify the first four decimal places on rounding. A second result restricts the possible correction to exponential decay. If $S_n\sim C n^p(\log n)^q\rho^n$ for fixed real $p,q$ and $C>0$, then necessarily $p=q=1$ and $C=2$. Existence of this asymptotic equivalent remains open.

An unconditional finite-size result bounds the logarithmic error in $S_n$ by $o(n^\varepsilon)$ for every fixed $\varepsilon>0$ at all leaf counts. It also gives convergent finite brackets and certifies $0.088134<\rho_4<0.088295$ for four matching unordered trees. [Pointwise rate, proof and independent reproduction](./finite-size.md)

Aldous and Janson posed the collision question in §4.6. PR #2311 derived the exact recurrence, proved existence of the rate, gave a lower bound and estimated 0.431753 by extrapolation. We use its recurrence and limit-existence argument. The finite certificate below supplies both inequalities independently of that extrapolation. The tagged-leaf occupation calculations in PR #3836 concern a different observable. [Original question and split law](https://arxiv.org/html/2303.02529v3#S4.SS6) · [PR #2311, pinned derivation](https://github.com/rpinho/unsolved-science/blob/7418a175ba7f634db9b97fe13236d500403caa59/submissions/solutions/ARXB-30006/artifacts/rpinho-same-shape-probability/proof.md) · [Occupation result](https://github.com/Okidoki9903/unsolved-science/pull/3836)

## Root split and normalization

Put $H_n=\sum_{i=1}^n1/i$, $H_0=0$. An ordered split into sizes $i,n-i$ has probability $n/(2H_{n-1}i(n-i))$. Let $S_k(n)=\sum_t P_n(t)^k$, so $S_n=S_2(n)$ and $S_k(1)=1$. To track an exponential test rate $r>0$ put

$$
x_{k,n}=\frac{S_k(n)}{n^k r^{nk/2}},\qquad x_n=x_{2,n},\qquad b_n=n x_n.
$$

The two orientations of unequal subtrees contribute the same unordered shape. At an even split, the two orientations of identical subtrees coincide. The recurrence in PR #2311 thus becomes, for $n\ge2$,

$$
2H_{n-1}^{\,k}x_{k,n}=\sum_{i=1}^{n-1}x_{k,i}x_{k,n-i}
-\mathbf{1}_{2\mid n}(1-2^{1-k})x_{2k,n/2}.
$$

Here and below an even-only term is omitted when $n$ is odd. The even contribution is nonnegative since $S_{2k}(m)\le S_k(m)^2$. For $k=2$, symmetry and $i+(n-i)=n$ give two bounds with positive coefficients,

$$
\sum_{1\le i<n,\ 2i\ne n}\frac{b_i b_{n-i}}i
\ \le\ H_{n-1}^2 b_n\ \le\ \sum_{i=1}^{n-1}\frac{b_i b_{n-i}}i. \tag{1}
$$

The lower bound discards the entire central split. The upper bound retains both orientations before the identical-subtree correction.

## Upper bound for every size

Take $r=0.43176$ and $N=20000$. Write $B_n=\sum_{i=1}^n b_i/i$. The integer certificate returns a rational $A<17.37$ satisfying

$$
\max_{1\le i\le N} b_i\le A,\qquad B_N\le H_N^2,\qquad A\le2H_N.
$$

Suppose these bounds hold through $n\ge N$. Equation (1) gives $H_n^2 b_{n+1}\le A B_n\le A H_n^2$. Also $B_{n+1}\le H_n^2+A/(n+1)\le H_{n+1}^2$, since $H_{n+1}=H_n+1/(n+1)$. The slope bound persists as $H_n$ increases. Induction proves $S_n\le A n r^n$ for every $n\ge1$, giving the upper bound on the rate.

`Collision.lean` formalizes this induction from (1) and the finite prefix hypotheses over exact rational numbers. The split-law interpretation and the numerical verification of those hypotheses are supplied separately below.

## Lower bound for every sufficiently large size

Use $r=0.43175$, the same $N$, and $t_i=2H_{i-1}+d$ with $d=2$. For $i<N$ put $e_i=(t_i-b_i)_+$ and set $e_i=0$ for $i\ge N$. The certificate verifies the strict inequality

$$
dH_{N-1}>5+\sum_{i=1}^{N-1}e_i\left(\frac1i+\frac1{N-i}\right)+\frac{2t_N}{N}. \tag{2}
$$

We prove $b_n\ge t_n$ by strong induction for $n\ge N$. Every smaller $b_i$ is at least $t_i-e_i\ge0$. In the right side of the lower estimate in (1), replacing each factor by $t_i-e_i$ costs at most $t_n\sum_{i<N}e_i(1/i+1/(n-i))$ against the full off-center sum for $t$, since $t_j\le t_n$ for $j\le n$. Omitting the center costs at most $2t_n^2/n$ against the full sum for $t$. For that full sum,

$$
\frac1{t_n}\sum_{i=1}^{n-1}\frac{t_i t_{n-i}}i
\ge \sum_{i=1}^{n-1}\frac{t_i}i
 -2\sum_{i=1}^{n-1}\frac{H_{n-1}-H_{n-i-1}}i
= H_{n-1}^2+dH_{n-1}-3 H_{n-1}^{(2)},
$$

where $H_j^{(2)}=\sum_{i=1}^j i^{-2}$. For the equality, $2\sum_{i<n}H_{i-1}/i=H_{n-1}^2-H_{n-1}^{(2)}$ by counting unequal pairs. The other sum equals $H_{n-1}^{(2)}$. Indeed, with $m=n-1$, it sums $1/(ij)$ over $1\le i,j\le m$ with $i+j>m$. On increasing $m-1$ to $m$, the two new borders contribute $2H_{m-1}/m+1/m^2$ and the removed diagonal contributes $\sum_{i<m}1/[i(m-i)]=2H_{m-1}/m$. The initial value at $m=0$ is zero.

We have $3H_{n-1}^{(2)}<5$ by summing through 5 and bounding the tail by $\int_5^\infty x^{-2}\,dx$. Each $1/(n-i)$ decreases with $n$. Also $t_n/n$ decreases for $n\ge2$, since $t_{n+1}=t_n+2/n$ and $t_n\ge2$. Thus (2) covers every $n\ge N$, including the starting induction step. Equation (1) yields $H_{n-1}^2 b_n\ge H_{n-1}^2 t_n$. Taking $n$th roots in $S_n\ge n t_n r^n$ gives the lower rate.

## Which power and logarithmic prefactors are possible?

Use $r=\rho$. Suppose $x_n\sim C n^{p-2}(\log n)^q$. For $n/2\le j\le n$, $x_j/x_n$ is bounded above and below by positive constants uniformly for all sufficiently large $n$.

* If $p<1$, the series $\sum_i x_i$ converges. The upper convolution for $x_n$, paired across its midpoint, gives $H_{n-1}^2\le O(\sum_i x_i)$ after division by $x_n$. This contradicts $H_{n-1}\to\infty$.
* If $p>1$, use only splits $n/3\le i<n/2$. Both factors there are comparable to $x_n$, giving $H_{n-1}^2\ge c n x_n$ for some $c>0$. The right side grows faster than $\log^2 n$.
* Hence $p=1$. For $q\le-1$ the partial sums of $x_i$ grow at most as $O(1+\log\log n)$, again too slowly for the convolution upper bound. For $q>-1$, put $G_n=\sum_{i\le n}x_i\sim C(\log n)^{q+1}/(q+1)$ by integral comparison. Let $m=\lfloor n/\log n\rfloor$. Then $G_m/G_n\to1$ and $x_{n-i}/x_n\to1$ uniformly for $1\le i\le m$. The off-center half-sum through $m$ is asymptotic to $x_n G_n$. The remaining half-sum, including its possible central term, is bounded by $O(x_n(G_n-G_m))=o(x_nG_n)$. The positive upper and lower convolutions therefore give $H_{n-1}^2\sim G_n$. Comparing powers and constants forces $q=1$ and $C=2$.

Thus the earlier fit $C n^{1.12}\rho^n$ cannot be the asymptotic equivalent. More general slowly changing or oscillatory factors are outside this argument. The interval for $\rho$ does not assume a prefactor.

## Reproduction and scope of verification

From this artifact directory, with Python 3.12 and the standard library, run

```sh
python certify.py > replay.json
cmp replay.json certificate.json
```

The script enumerates unordered shapes through 13 leaves and checks the second and fourth moments. It seeds the enclosure with exact `Fraction` arithmetic through 32 leaves. Thereafter all values are integers in units of $10^{-18}$. Harmonic numbers are enclosed by summing the floor or ceiling of each positive reciprocal. Positive convolution terms use the required outward endpoints. For the subtracted fourth moment, an upper second moment uses a lower fourth moment (zero is valid beyond the seed). A lower second moment uses an upper fourth moment computed by dropping the nonnegative eighth-moment correction. The script also checks both enclosures against exact recursion at sizes 33 through 44. The bounds in (2) round each deficit and both divisions upward. The saved certificate includes exact rational margins for the three induction checks.

To compare the 13 initial second moments with the earlier published reference as well, use

```sh
curl -fsSL 'https://raw.githubusercontent.com/rpinho/unsolved-science/7418a175ba7f634db9b97fe13236d500403caa59/submissions/solutions/ARXB-30006/artifacts/rpinho-same-shape-probability/same_shape_3000.json' -o reference.json
python certify.py --reference reference.json > replay.json
cmp replay.json certificate.json
```

The script authenticates that reference by SHA-256. The earlier extrapolation is unused in either induction. From the repository root with Lean 4.36.0 on PATH, run

```sh
python tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/ARXB-30006/artifacts/rickydash-shape-collision-rate/Collision.lean
```

Lean checks the upper induction. The fixed-point arithmetic, lower induction and prefactor argument can be reviewed separately. The results apply to independent draws from the discrete critical beta-splitting model. Agreement between observed phylogenies is a separate empirical question.

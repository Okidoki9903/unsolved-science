# Nested matches determine the error scale of the two all-pair Poisson maxima

Let $P_n$ be the distribution of the largest repeated fringe-clade size in a discrete critical beta-splitting tree. For either child convention, and for **each** of the two earlier independent Poisson maximum laws $Q_n$, we obtain
$$
 0<\limsup_{n\to\infty}(\log\log n)^2 d_{\rm TV}(P_n,Q_n)<\infty. \tag{1}
$$
Thus $O((\log\log n)^{-2})$ holds at every sufficiently large host and cannot be improved to little-oh uniformly. The lower bound is along an infinite sequence of host sizes. In particular, neither earlier approximation admits an $O(n^{-\gamma})$ error for any fixed $\gamma>0$. A different approximation using threshold-minimal pairs does achieve polynomial error. [Definitions of the earlier laws](./maximum-law.md) · [Polynomial approximation](./terminal-poisson.md)

The source question concerns two clades of equal shape anywhere in one tree. Counting all matching pairs allows an equal pair of parents and an equal pair of their children both to contribute. The earlier cut argument bounds dependent descendants in a window. Here we count the contribution of matching parents by the size of their largest child. Its removal gives a coupling across *all* thresholds and a family of events witnessing the error. [Aldous and Janson, Open Problem 7(ii)](https://arxiv.org/html/2303.02529v3#S4.SS6) · [Brandenberger, Chin and Mossel](https://arxiv.org/html/2609.24973v1#S3) · [Earlier cut argument](./windows.md) · [Related rare-pattern results for conditioned Bienaymé trees](https://arxiv.org/abs/2607.22291)

A later sibling-size expansion computes the exact upper limits in (1) and establishes a positive lower limit for each convention. [Leading constants and oscillation proof](./sibling-expansion.md)

## Which pairs are counted twice?

Write $N_j$ for the number of size-$j$ clades, $M_j=\mathbb E N_j$, $b_j=\mathbb E\binom{N_j}{2}$, and $S_j$ for the probability that two independent $j$-leaf trees have the same shape. The unrestricted exact-pair and squared-mean Poisson rates are $v_j=b_j S_j$ and $u_j=M_j^2S_j/2$. Each earlier law returns the largest size with at least one independent Poisson mark, with default zero. Write $W_m$ for the number of equal pairs among clades minimal at threshold $m$, $\mu_m=\mathbb E W_m$, and $\eta_m=\mu_m-\mu_{m+1}$. The threshold-minimal law uses independent Poisson marks of means $\eta_m$ at $m\ge2$ with default one for $n\ge2$. Its strict CDF is $e^{-\mu_m}$.

In an individual tree, let $Y_m$ count equal pairs of size $m$, and let $V_m$ count equal pairs of parents whose largest child has size exactly $m$. Count a parent pair once when its split has equal child sizes. For any repeated nonleaf shape of size $j$ and largest child size $g$, its occurrence pairs contribute to $W_m$ exactly for $g<m\le j$. Taking the difference of adjacent indicators and summing over pairs gives
$$
 W_m+V_m=W_{m+1}+Y_m,\qquad \eta_m=v_m-d_m,\qquad d_m=\mathbb E V_m,\quad m\ge2. \tag{2}
$$
Since $W_m$ is pathwise nonincreasing, $0\le d_m\le v_m$. The Lean identity checks the indicator sum for every finite list of parent and child sizes with arbitrary multiplicities. The antichain injection establishes the required monotonicity. [Indicator proof](./NestedPairs.lean) · [Antichain proof](./TerminalPairRate.lean)

For child sizes $j$ and $i\le j$ let $C_{j,i}$ denote the unconditional collision power of parents with that root split. Put $q=q_{j+i}(i)=(j+i)/(2H_{j+i-1}ij)$. For $i<j$ the ordered value is $2q^2S_iS_j$ and the unordered value is $4q^2S_iS_j$. At $i=j$ the ordered value is $q^2S_j^2$ and the unordered value is $q^2(2S_j^2-S_{j,4})$, where $S_{j,4}=\sum_t p_j(t)^4$. The last subtraction removes double counting when both children have the same shape. In particular $C_{j,i}\le4q^2 S_i S_j$. Since distinct potential parents of one size have independent shapes conditional on their locations,
$$
 d_j=\sum_{i=1}^j b_{j+i}\, C_{j,i}, \tag{3}
$$
where $b_k=0$ for $2k>n$. [Root collision recursion](./check_windows.py) · [Finite calculation](./nested_pairs.py)

## Upper bound for all host sizes

Write $\rho=\lim S_j^{1/j}$, $L=\log(1/\rho)$, $c_n=2\log n/L$, $a=\lfloor (1-s)c_n\rfloor$, and $B=\lceil 2c_n\rceil$ for a fixed small $0<s<1/4$. Put $g_j=(\log j)/j^2$ for $j\ge2$. On any fixed logarithmic band around $c_n$, the primary clade-count bounds give $M_j\asymp ng_j$ and $\operatorname{Var}N_j=O(n)$ uniformly. Thus
$$
 b_j=\tfrac12(M_j^2-M_j+\operatorname{Var}N_j)\asymp n^2g_j^2.
$$
In particular $b_{j+i}/b_j$ is bounded above and below by positive constants uniformly for $a\le j\le B$, $1\le i\le j$, and large $n$. Both sizes then lie between $a$ and $2B$. [Lemma 3.1 and its proof](https://arxiv.org/html/2609.24973v1#S3)

Since $q_{j+i}(i)\le 1/(iH_j)$, summing (3) gives $d_j/v_j\le C H_j^{-2}\sum_{i\ge1}S_i/i^2\le C' H_j^{-2}$. For the reverse estimate keep just $i=1$. Here $S_1=1$, $q_{j+1}(1)\ge1/(2H_j)$, and $b_{j+1}/b_j$ is bounded below. Consequently
$$
 \frac{c}{H_j^2}\ \le\ \frac{d_j}{v_j}\ \le\ \frac{C}{H_j^2},\qquad a\le j\le B . \tag{4}
$$

Independently at each size, form the old exact-pair process by adding a Poisson count of mean $d_j$ to the kept count of mean $\eta_j$. Give the new law its usual default one and let $X$ be its maximum. If $X\ge a$, the old and new maxima can differ only if a removed mark lies above $X$. On $a\le j\le B$ the probability of such a mark at $j$ is at most $d_j e^{-\mu_j}$ by independence. By (4), $d_j\le C'(\log\log n)^{-2}\eta_j$ there for large $n$. The resulting sum introduces no factor for the number of sizes, since
$$
 \sum_{j=a}^B\eta_j e^{-\mu_j}
 \le\sum_{j=a}^B(e^{-\mu_{j+1}}-e^{-\mu_j})\le1.
$$
The lower-tail probability $\Pr(X<a)=e^{-\mu_a}$ is superpolynomially small since $\mu_a\ge b_aS_a=n^{2s+o(1)}$. Above $B$ the total old exact-pair intensity is bounded by $n^2\sum_{j>B} S_j/(2j^2)=n^{-2+o(1)}$, using $S_j=\exp(-Lj+o(j))$. The estimate for $X<a$ also covers the differing defaults at size zero or one. Hence the discrepancy in this coupling is $O((\log\log n)^{-2})$. The true law differs from the kept maximum by $O(n^{-7/10})$, giving the required upper bound for the exact-pair maximum. [Threshold-minimal approximation theorem](./terminal-poisson.md)

The squared-mean and exact-pair *old* maxima differ by $O(n^{-\beta})$ in total variation for every fixed $\beta<1$, $\beta>0$. For $a\le j\le B$,
$$
 |u_j-v_j|=\tfrac12 S_j|M_j-\operatorname{Var}N_j|\le C n S_j.
$$
Couple the common part of the two Poisson rates at each size. The chance of a difference on this band is at most $\sum |u_j-v_j|\le n^{-1+2s+o(1)}$. The two upper tails above $B$ cost $n^{-2+o(1)}$ by disjointness, and the chance of no exact-pair mark at or above $a$ is at most $e^{-\mu_a}$. Choose $s$ small enough that $1-2s>\beta$. This gives the same upper bound in (1) for the squared-mean law.

## A subsequence that forces the error

Define $t_j=g_j^2 S_j$ and $T_m=\sum_{j\ge m}t_j$. Since $t_j^{1/j}\to\rho$, the comparison with geometric series gives $T_m^{1/m}\to\rho$. There are infinitely many $m$ with $t_m\ge(1-\rho)T_m/2$. Otherwise $T_{m+1}/T_m>(1+\rho)/2$ eventually, contradicting the root limit.

Along these $m$, take $n=\lceil T_m^{-1/2}\rceil$. Then $m\sim2\log n/L$ and $n^2T_m\to1$. The size-$m$ exact-pair intensity $v_m$ is bounded below since $b_m\asymp n^2g_m^2$. The sum $\nu_m=\sum_{j\ge m}v_j$ is bounded above. Through $2m$ use $v_j\le Cn^2t_j$, and beyond $2m$ use $n^2\sum_{j>2m}S_j=n^{-2+o(1)}$. Now (2)–(4) give
$$
 \nu_m-\mu_m=\sum_{j\ge m}d_j\ \ge\ d_m\ \ge\ c/H_m^2.
$$
At the single event that the maximum is less than $m$, the two proxy probabilities therefore differ by
$$
 e^{-\mu_m}-e^{-\nu_m}\ge e^{-\nu_m}(\nu_m-\mu_m)\ge c'/H_m^2.
$$
Approximating the true law by the kept law costs $O(n^{-7/10})$, and replacing the exact-pair law by the squared-mean law costs $O(n^{-\beta})$. Both are negligible on this scale. Since $H_m\sim\log\log n$, this proves the positive lower limsup in (1) for each approximation and each child convention. The argument uses only the root limit of $S_j$. It does not assume a pointwise prefactor or convergence of $S_{j+1}/S_j$.

## Checks at finite sizes

At 100 leaves the total variation distance between the Poisson maxima with rates $v_j$ and $\eta_j$ is in $[0.02793711,0.02793712]$ ordered and $[0.05857070,0.05857071]$ unordered. The disagreements of the specified thinning coupling are about 0.04272 and 0.09603, respectively. Coupling disagreement is an upper bound on distance. Exact finite errors against the true tree law were checked separately. [All six finite coupling comparisons](./nested-pairs.json) · [True finite law](./finite-maximum.md) · [Kept-law errors](./terminal-poisson.md)

| Leaves | Child order | Size $j$ | Fraction $d_j/v_j$, rounded outward |
|---:|---|---:|---:|
| 1,000 | Ordered | 8 | [0.07056151, 0.07056152] |
| 1,000 | Unordered | 11 | [0.12735758, 0.12735759] |
| 10,000 | Ordered | 11 | [0.06067591, 0.06067592] |
| 10,000 | Unordered | 16 | [0.10777967, 0.10777968] |

Each row uses the previously certified size-count moments for its host. A separate implementation recovered all four shares using the difference of adjacent minimal-pair intensities. The checking program grouped pairs by parent shape in 8,749 enumerated trees and checked 34,028 threshold identities and 67 split powers. Exact rational root-split calculations at 32, 64 and 100 leaves gave all 190 terminal intensities independently of the parent formula. The second program counts equal-sized locations at their lowest common ancestor and conditions on the kept maximum to verify the thinning costs. [Primary calculation](./nested_pairs.py) · [Independent verifier](./verify_nested_pairs.py) · [Verification counts](./nested-pairs-verification.json)

Run from this directory with Python 3.10 or later and Lean 4.36.0.

~~~sh
python nested_pairs.py > replay-nested.json
cmp replay-nested.json nested-pairs.json
python verify_nested_pairs.py replay-nested.json > replay-nested-check.json
cmp replay-nested-check.json nested-pairs-verification.json
lean -o NestedPairs.olean NestedPairs.lean
LEAN_PATH=. leanchecker NestedPairs
~~~

Equation (1) gives a scale, with unspecified multiplicative constants. It does not give a positive all-host lower bound at this scale, an exact limsup constant, or a numerical error guarantee for a particular untested host. The finite and asymptotic claims concern tree shapes under the critical beta-splitting model.

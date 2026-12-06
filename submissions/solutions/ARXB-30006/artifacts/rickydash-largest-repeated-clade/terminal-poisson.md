# A polynomial error rate for the largest repeated clade

In one discrete critical beta-splitting tree with $n$ leaves, let $R_n$ be the largest number of leaves in a shape occurring at two distinct fringe clades. Ignore branch lengths and leaf labels. For ordered trees retain the two child positions, and for unordered trees forget them. In both conventions there is a computable discrete law $Q_n$ such that
$$
 d_{\rm TV}\bigl(\mathcal L(R_n),Q_n\bigr)=O(n^{-7/10}).
$$
The bound covers every event in the maximum, including nonconsecutive sets of sizes. Its implicit constant and the leaf count at which a prescribed error is attained are unspecified. At 100 leaves the measured total variation errors are about 0.01314 ordered and 0.01535 unordered. [Certified finite results](./terminal-poisson.json)

Aldous and Janson ask how large a clade can occur twice in one tree. Brandenberger, Chin and Mossel proved logarithmic order and estimates for the counts and probabilities of individual shapes. The two earlier Poisson approximations used all matching pairs at each unrestricted size. Here each threshold uses only the smallest clades reaching it. The resulting counts are nested, and their independent-Poisson approximation has an algebraic whole-distribution error rate. Related work by Kortchemski and Vetter treats rare local patterns and clustering in conditioned Bienaymé trees. Our statistic matches two random shapes at distant locations in a critical beta-splitting tree. [Original problem, §4.6](https://arxiv.org/html/2303.02529v3#S4.SS6) · [Extremal shapes and clade counts](https://arxiv.org/html/2609.24973v1#S3) · [Earlier maximum law](./maximum-law.md) · [Kortchemski and Vetter](https://arxiv.org/abs/2607.22291)

The limiting occupation formula removes all host-size recursions and retains the polynomial rate. [Formula and large finite quantiles](./occupation-poisson.md)

## A probability law from the threshold counts

Fix an integer $m\ge2$. A clade is minimal at $m$ when it has at least $m$ leaves and both children have fewer than $m$. Such clades form an antichain. Let $W_m$ count unordered pairs of distinct minimal clades with the same shape, and let $\mu_m=\mathbb E W_m$. In either shape convention the exact threshold identity is $\{R_n\ge m\}=\{W_m>0\}$. [Proof of the threshold identity](./finite-maximum.md)

**Monotonicity lemma.** For every finite tree and $m\le k$, one has $W_k\le W_m$. Inside each clade minimal at $k$ choose one descendant minimal at $m$. Make the choice of its shape a function of the starting shape, for example by choosing the first eligible descendant in a canonical ordered representative. For unordered shapes one may first sort the two canonical child encodings at every split. An arbitrary tie between occurrences of the chosen shape is harmless. Distinct starting clades are disjoint, so the map to descendant occurrences is injective. It sends any pair with matching starting shapes to a pair with matching descendant shapes. The induced map on pairs is also injective. This proves the count inequality even when many matches share a clade. A Lean proof realizes the selected occurrences as an ordered sublist and counts all equal pairs, with multiplicities. Applying it to a canonical representative gives the unordered argument above. [Pathwise count proof](./TerminalPairRate.lean)

Set $h=\lfloor n/2\rfloor$. For $n\ge2$, take independent Poisson variables indexed by $j=2,\ldots,h$ with means $\mu_j-\mu_{j+1}$, and return the largest occupied size with default value 1. All intensities are nonnegative by the lemma and $\mu_{h+1}=0$ by disjointness. This defines $Q_n$. Its strict CDF is
$$
 Q_n(X<m)=e^{-\mu_m}\quad(m\ge2).
$$
For $n=1$ both laws put unit mass at zero. The independent variables define the approximation only. The proof below concerns its maximum.

For a fixed threshold, write $N_j$ for the total number of size-$j$ clades, $b_{jr}=\mathbb E\binom{N_j}r$, and $A_j$ for the minimal shapes of that size. Let $p_j(t)$ be the unconditional probability of shape $t$ in a $j$-leaf tree. Define $a_{jr}=\sum_{t\in A_j}p_j(t)^r$ and $a_j=a_{j1}$. The deterministic input to the law is
$$
 \mu_m=\sum_{j=m}^{\min(2m-2,h)} b_{j2}\,a_{j2}.
$$
Conditional on their locations, distinct clades of a fixed size have independent shapes. Each potential pair thus contributes $a_{j2}$. The split law gives both factors by finite recursion. Evaluating this formula needs neither the asymptotic center nor the limiting collision rate. [Finite moment and split recursions](./finite-mixture.md) · [Runnable construction](./terminal_poisson.py)

## Quantitative theorem

Let $S_j=\sum_t p_j(t)^2$, $\rho=\lim S_j^{1/j}\in(0,1)$ and $L=\log(1/\rho)$. Suppose $\limsup_j(\max_t p_j(t))^{2/j}\le\Theta<\rho$. Put
$$
 r=\frac{\log(\rho/\Theta)}{L}.
$$
Then $d_{\rm TV}(\mathcal L(R_n),Q_n)=O(n^{-\alpha})$ for every $0<\alpha<\min(1,r)$. We use the following established inputs for this specific model.

- At sizes $j=\Theta(\log n)$ the mean $M_j=\mathbb E N_j$ is of order $n\log(j)/j^2$, the variance of $N_j$ is $O(n)$ uniformly, and $N_j\le n/j$ deterministically. Uniformity on any fixed logarithmic band follows from the bounds along every sequence in that band. [Brandenberger, Chin and Mossel, Lemma 3.1 and its proof](https://arxiv.org/html/2609.24973v1#S3)
- Ordered shapes have $\rho\ge0.27467$ and $\Theta=0.1075$ is valid by the extremal-atom product bound. For unordered shapes $\rho\ge0.43175$ and one may take $\Theta=0.48610^2$ from the finite upper certificate for their most likely shape. Both rational pairs obey $\rho_{\rm low}^{17}>\Theta^{10}$, hence $r>7/10$. The last comparisons use integers only. [Ordered collision and atom proofs](./poisson.md) · [Unordered collision-rate certificate](https://github.com/RickyDash/unsolved-science/blob/0eabe491d6de804db7c316f0b37c55b09cdbec5e/submissions/solutions/ARXB-30006/artifacts/rickydash-shape-collision-rate/finite-size.md) · [Unordered atom certificate](https://github.com/RickyDash/unsolved-science/blob/edbce270638270c83abc921a633d77ca8c87e9a2/submissions/solutions/ARXB-30006/artifacts/rickydash-most-likely-unordered/proof.md) · [Integer proof](./TerminalPairRate.lean)

**Central thresholds.** Fix $\alpha$ as in the theorem. Choose $0<s<1$ so that $1-4s>\alpha$ and $r-(3+r)s>\alpha$. Put $b=2\log n/L$, $a=\lfloor(1-s)b\rfloor$ and $B=\lceil2b\rceil$. For large $n$ consider $a\le m\le B$. All relevant $j$ lie in $[a,2B]$, a band of $O(\log n)$ logarithmic sizes. In this band each eligible $a_j$ is at least the probability of the balanced split. With $i=\lfloor j/2\rfloor$ both children lie below $m$ for $j\le2m-2$. Hence
$$
 a_j\ge\frac{j}{2H_{j-1}i(j-i)}\ge\frac{2}{jH_{j-1}}.
$$

Let $K_j$ be the number of minimal clades at size $j$, and $s_{j2}=a_{j2}/a_j^2$. Conditional on the stopped skeleton, matching-pair indicators at disjoint clades are independent. The finite zero-event inequality and the variance bound for its random intensity give
$$
 |\Pr(R_n<m)-e^{-\mu_m}|
 \le \sum_j (b_{j2}a_j^2+6b_{j3}a_j^3)s_{j2}^2
      +6\sum_j b_{j3}a_{j3}
      +\tfrac12\left(\sum_j s_{j2}\sqrt{\operatorname{Var}\binom{K_j}{2}}\right)^2 .
 \tag{1}
$$
The finite inequality holds for every $n,m$. It follows by conditioning in the Arratia–Goldstein–Gordon zero-event bound, then using the second derivative bound for the conditional exponential. [Finite proof and constants](./finite-mixture.md) · [Arratia, Goldstein and Gordon, Theorem 1](https://doi.org/10.1214/aop/1176991491)

The first sum in (1) is bounded by $n^{3+o(1)}\max_{a\le j\le2B}S_j^2$. Indeed $a_{j2}\le S_j$, all inverse factors $a_j^{-1}$ grow at most polylogarithmically, and $b_{jk}\le n^k$ for $k=2,3$. For the last sum, conditional thinning at one size gives
$\operatorname{Var}K_j=a_j^2\operatorname{Var}N_j+a_j(1-a_j)M_j=O(n)$.
On $0,\ldots,\lfloor n/j\rfloor$, the map $k\mapsto\binom{k}{2}$ is $n/j$-Lipschitz. Applying the variance identity with an independent copy yields $\operatorname{Var}\binom{K_j}{2}=O(n^3)$. Thus the last term has the same bound as the first. Since $S_j=\exp(-Lj+o(j))$, both bounds are $n^{-1+4s+o(1)}$.

For the middle term use $a_{j3}\le(\max_t p_j(t))S_j$. The atom and collision rates give $a_{j3}\le\exp(-(3+r)Lj/2+o(j))$. Multiplying by $O(n^3\log n)$ gives $n^{-r+(3+r)s+o(1)}$. Each use of $o(1)$ here is uniform on $a\le j\le2B$ because $a\to\infty$ and $2B=O(a)$. The central CDF error is therefore $O(n^{-\alpha-\delta})$ for some $\delta>0$.

**Tails and total variation.** At size $j=a$ every shape is minimal at $a$. Jensen's inequality gives
$$
 \mu_a\ge b_{a2}S_a\ge\tfrac12(M_a^2-M_a)S_a=n^{2s+o(1)}.
$$
Consequently $Q_n(X<a)$ is smaller than every fixed inverse power of $n$, and (1) also bounds $\Pr(R_n<a)$ by $O(n^{-\alpha-\delta})$. Above $B$, the union bound for unrestricted matching pairs and the bound for their means give
$$
 \Pr(R_n\ge B),\quad 1-e^{-\mu_B}
 \ \le\ \sum_{j=B}^n\frac{n^2S_j}{2j^2}=O(n^{-2+o(1)}).
$$
For the second estimate use $\mu_B\le\sum_{j\ge B}b_{j2}S_j$. The geometric sum follows by taking $\sup_{j\ge B}|j^{-1}\log S_j+L|\to0$. The same upper bound also holds if an actual pair is impossible at some large size.

Inside $[a,B)$ each probability mass is a difference of adjacent CDF values. Its absolute error is at most twice the central CDF error. Outside that interval the sum of absolute errors is bounded by the two laws' total outside mass. The $O(\log n)$ interior atoms cost $O(\log n\,n^{-\alpha-\delta})$. Dividing the full sum by two proves the claimed total variation rate.

Removing nested parent matches from the two earlier approximations explains their slower error scale. [Quantitative comparison and subsequential lower bound](./nested-pairs.md)

## Finite checks and reproduction

| Leaves | Ordered TV error | Unordered TV error |
|---:|---:|---:|
| 32 | [0.00251466, 0.00251468] | [0.00535921, 0.00535922] |
| 64 | [0.00687395, 0.00687396] | [0.01339987, 0.01339989] |
| 100 | [0.01314233, 0.01314235] | [0.01535004, 0.01535005] |

All six intervals lie strictly below the errors of both earlier all-pair approximations at the same hosts. The errors of the new law increase across these three measured host sizes. An asymptotic upper rate provides no monotone-in-$n$ guarantee or all-host ranking. [New 190 strict CDF enclosures and six errors](./terminal-poisson.json) · [Previous errors and exact finite control](./finite-maximum.md)

The first implementation propagates factorial pair counts up from the root split recurrence. Its verifier counts a pair at its unique lowest common ancestor, subtracts excluded root splits from the full collision power and bounds exponentials by rational alternating sums. Both use the previously certified finite distribution as their comparison target. Direct shape enumeration checked 42,777 adjacent-threshold count inequalities in 8,751 trees and 67 expectations against the split formula. The finite tests do not establish the asymptotic exponent. Lean 4.36.0 checks the deterministic monotonicity theorem and the two integer rate comparisons. The stochastic estimates and the passage to total variation are the mathematical argument above, submitted for human review. [Independent verifier](./verify_terminal_poisson.py) · [Verification counts](./terminal-poisson-verification.json)

Run from this directory with Python 3.10 or later. The numerical checks use the standard library.

~~~sh
python terminal_poisson.py > replay-terminal.json
cmp replay-terminal.json terminal-poisson.json
python verify_terminal_poisson.py replay-terminal.json > replay-terminal-check.json
cmp replay-terminal-check.json terminal-poisson-verification.json
lean -o TerminalPairRate.olean TerminalPairRate.lean
LEAN_PATH=. leanchecker TerminalPairRate
~~~

The exponent $7/10$ is a certified choice and optimality is open. The theorem is specific to the shape distribution and clade-count estimates of the critical beta-splitting model. It does not assert a rate for the earlier unrestricted-pair Poisson maxima or describe errors for empirical phylogenies.

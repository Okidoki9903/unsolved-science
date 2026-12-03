# Clades whose leaf count grows with the tree

Let $N_{n,j}$ count every clade with exactly $j$ leaves in one critical beta-splitting tree with $n$ leaves. Take distinct sizes $j_1,\ldots,j_d$, where $d$ is fixed. If $j_r/\sqrt{n\log n}\to c_r\in(0,\infty)$, their counts converge **jointly to independent Poisson variables** of means
$$
 \lambda_r=\frac{1}{2\zeta(2)c_r^2}.
$$
Distinct integer sizes may have the same $c_r$. For example, if $j\sim(\sqrt3/\pi)\sqrt{n\log n}$, the limiting chance that **both** sizes $j$ and $j+1$ occur is $(1-e^{-1})^2$. Clades are defined by descendant leaf sets. Neither leaf labels nor left–right orientation affects their counts.

This addresses growing coordinates of Aldous and Janson's Open Problem 9. Brandenberger, Chin and Mossel prove fixed-size and fixed-shape central limit theorems in this model. The earlier joint theorem in this PR uses the common normalization $\sqrt n$. At the scale in the display a single coordinate has bounded mean, so that normalization loses its distribution. Holmgren and Janson prove growing-size Poisson and normal laws for binary search trees and random recursive trees. The split distribution used here is the critical phylogenetic model. [Original question, §4.8](https://arxiv.org/html/2303.02529v3#S4.SS8) · [Fixed-size theory](https://arxiv.org/html/2505.24821v3#S4) · [Extended recursive-statistic bounds](https://arxiv.org/html/2611.00347v1) · [Earlier joint theorem](./proof.md) · [Holmgren and Janson](https://arxiv.org/abs/1406.6883)

## Quantitative statement

Put $\mathcal J=\{j_1,\dots,j_d\}$, $J=\min\mathcal J$, $H_k=\sum_{i=1}^k1/i$, $M_j=\mathbb E N_{n,j}$, and $\mu=\sum_{j\in\mathcal J}M_j$. For fixed $d,C$ assume $\max\mathcal J\le C J$, $n\ge8\max\mathcal J$, and let $J\to\infty$. Uniformly over these integers,
$$
 \begin{aligned}
 \operatorname{Var}N_{n,j}&=M_j(1+O(H_J^{-1})),\\
 |\operatorname{Cov}(N_{n,j},N_{n,k})|&=O(\sqrt{M_j M_k}/H_J)\quad(j\ne k),\\
 d_{\rm TV}\!\left(\mathcal L((N_{n,j})_{j\in\mathcal J}),
          \bigotimes_{j\in\mathcal J}\operatorname{Pois}(M_j)\right)
       &\le O\!\left(\frac{\mu+\sqrt\mu}{H_J}\right).
 \end{aligned} \tag{1}
$$
Here total variation is the supremum of event-probability differences. The implicit constants may depend on $d,C$. In particular the Poisson approximation converges in total variation when $\mu=o(H_J)$. Whenever $\mu\to\infty$, the vector with coordinates $(N_{n,j}-M_j)/\sqrt{M_j}$ converges to independent standard normals. The assertions can overlap at slowly diverging means.

## Predictable counts of children

Use the oriented split probabilities $q_s(i)=s/[2H_{s-1}i(s-i)]$, $1\le i<s$. Reveal splits in a deterministic exploration order. At a split of size $s$ let $B_j$ count its children of size $j$. Define
$$
 b_j(s)=\mathbb E(B_j\mid s)=
 \begin{cases}
 (1/j+1/(s-j))/H_{s-1},&s>j,\\
 0,&s\le j .
 \end{cases}
$$
Put $b(s)=\sum_j b_j(s)$ and $d(s)=\sum_{i:\ i,s-i\in\mathcal J}q_s(i)$. This last quantity is the probability of two target children, and includes a balanced split into two children of the same target size. Sums indexed by $t$ below run over the $n-1$ splits, of sizes $s_t$. For $n>\max\mathcal J$ every target clade is a child exactly once. Thus
$$
 N_{n,j}=\sum_t B_{t,j},\qquad A_j=\sum_t b_j(s_t),\qquad
 Y_j=N_{n,j}-A_j
$$
is a decomposition into a predictable compensator and the terminal value $Y_j$ of a centered martingale. In particular $\mathbb E A_j=M_j$.

The main model-specific estimate is
$$
 \operatorname{Var}A_j=O(M_j/H_j^2),\qquad n\ge8j. \tag{2}
$$
To prove it, let $m_s=\mathbb E N_{s,j}$, $\phi_j=H_{j-1}/[\zeta(2)j(j-1)]$, and $\epsilon_s=m_s-\mathbf1_{\{s=j\}}-s\phi_j$. The expected compensator in a subtree of size $s$ is $m_s-\mathbf1_{\{s=j\}}$ because it counts births strictly below that root. Its martingale of conditional expectations gains a deterministic toll $b_j(s)$ plus the two child expectations minus the parent expectation at a split. The conditional variance of this increment equals $\operatorname{Var}(\epsilon_i+\epsilon_{s-i}\mid s)$. Centering decreases the second moment and every nonroot vertex is a child once. Orthogonality gives
$$
 \operatorname{Var}A_j
 \le 2\sum_{s=1}^n\mathbb E N_{n,s}\,\epsilon_s^2. \tag{3}
$$

We spell out control of (3) because the single residual of order one at $s=j$ for the unadjusted size count would give a much weaker estimate. For $s\le j$, $\epsilon_s=-s\phi_j$. For $s>j$, tagging a uniform leaf and using the signed finite occupation estimate gives
$$
 0\le\epsilon_s=m_s-s\phi_j\le \frac{sH_{j-1}}{8j(s-j)}. \tag{4}
$$
The companion proof of (4) starts from Aldous and Janson's finite harmonic-descent formula and its Mellin transform. The limiting occupation identity and (4) imply $M_j\asymp nH_j/j^2$ for $n\ge8j$ and $|M_j-n\phi_j|=O(H_j/j)$. They also give $\mathbb E N_{n,s}\lesssim nH_s/s^2$ for $2\le s\le4j$ because $n\ge2s$. At $s=1$ the count is $n$. [Tagged-leaf occupation law](https://doi.org/10.1214/24-ECP645) · [Primary finite formula](https://arxiv.org/html/2412.12319) · [Proof of the signed estimate (4)](https://github.com/RickyDash/unsolved-science/blob/be3e550231dd11ebc9f5be669be02800e30e3e20/submissions/solutions/ARXB-30006/artifacts/rickydash-uniform-occupation/proof.md)

* For $s\le j$ the total in (3), apart from the factor 2, is at most $O(njH_j\phi_j^2)=O(M_jH_j^2/j)$.
* For $s=j+t$ with $1\le t\le j^{1/3}$, BCM Theorem 1.1(iii) with $c=6$, $\ell=1$, supplies $a(j+t,j)\le6/(tH_j)$ for large $j$ since $d_1=5/14>1/3$. Here $a(s,j)$ is the probability that a tagged leaf visits size $j$, and $m_s=(s/j)a(s,j)$. This bounds $\epsilon_s$ by $12/(tH_j)$. For $j^{1/3}<t\le3j$, (4) gives $\epsilon_{j+t}\le H_j/(2t)$. Summing the squared bounds costs $O(H_j^{-2}+H_j^2j^{-1/3})=O(H_j^{-2})$. Each occupation in this range is $O(M_j)$. [BCM short-range estimate](https://arxiv.org/html/2505.24821v3#S1)
* For $s>4j$, (4) gives $\epsilon_s\le H_j/(6j)$. The expected number of clades larger than $K$ is at most $nH_K/K-1$ for $n>K$. This bound follows by induction on the first split with upper comparison $sH_K/K-1$ above $K$ and zero below or at it. Its one-step excess is $2\sum_{i=1}^K q_s(i)(iH_K/K-1)\ge0$ since reweighting the distribution proportional to $1/i$ by the increasing function $s/(s-i)$ increases its mean. With $K=4j$ this part is $O(M_jH_j^2/j)$. [Finite deletion bound with details](https://github.com/RickyDash/unsolved-science/blob/1ef3553aaea0b21f524929ca345b325608c668f0/submissions/solutions/ARXB-30006/artifacts/rickydash-largest-repeated-clade/occupation-moments.md)

As $H_j^2/j=O(H_j^{-2})$, these bounds prove (2). The mean comparisons imply $M_j\asymp\mu$ for each of the finitely many comparable sizes. Also $b(s)=O_d(1/H_J)$. A pair of target children of sizes $j,k$ requires a parent of size $j+k$, for which $\mathbb E N_{n,j+k}=O_{d,C}(\mu)$. Its particular oriented split has probability $O_C(1/(JH_J))$. Summing these bounds gives
$$
 \mathbb E\sum_t d(s_t)=O_{d,C}(\mu/(JH_J)),\qquad
 \mathbb E\sum_t b(s_t)^2=O_d(\mu/H_J). \tag{5}
$$

## A finite coupling to independent Poisson variables

For **any** distinct target sizes $2\le j<n$ there is an explicit bound
$$
 d_{\rm TV}\le
  2\mathbb E\sum_t d(s_t)+\mathbb E\sum_t b(s_t)^2
       +\sum_{j\in\mathcal J}\sqrt{\operatorname{Var}A_j}. \tag{6}
$$
At one split compare its child-count vector $B$ to independent Poisson variables of means $b_j(s)$. Use the intermediate signed measure with mass $1-b$ at zero and $b_j(s)$ at the $j$-th unit vector. A split has at most two children. Replacing an outcome of two children by its two singletons minus one zero changes the half-sum of absolute masses by at most twice its probability. Thus the first distance is at most $2d(s)$. For the independent Poisson vector the deficit relative to the intermediate measure at all the singletons is exactly $b(1-e^{-b})$, and the differences at zero and all larger outcomes have the opposite sign. Hence the local total variation is at most $2d(s)+b^2$. This argument also covers $b>1$ by the triangle inequality for signed measures of equal total mass.

Construct independent unit-rate Poisson processes $\Pi_j$ and extra independent uniforms. At each step read the increment of clock $j$ over a new interval of length $b_j(s_t)$. The lengths are determined by prior steps. Given that history the increments are independent Poisson draws of the required means: after each finite step, the unexamined futures of all the clocks are again independent unit-rate processes. Use a maximal coupling to draw the split's child-count vector conditional on these increments and an extra uniform, then sample the remaining split conditional on its child-count vector. This preserves the tree law. A union bound on the local mismatches gives the first two terms of (6) when comparing the tree counts to $(\Pi_j(A_j))_j$.

For each $j$, reveal the *entire other clocks* and the auxiliary uniforms at time zero. They are independent of $\Pi_j$. Each successive right endpoint on clock $j$ is then a stopping time in this enlarged filtration: the next interval length is known at the previous endpoint. Induction also covers intervals of length zero. The final endpoint $A_j$ is bounded by $2(n-1)$. Applying optional sampling to $\Pi_j(t)-t$ at the minimum and maximum of $A_j$ and the deterministic $M_j$ gives
$$
 \mathbb E|\Pi_j(A_j)-\Pi_j(M_j)|=\mathbb E|A_j-M_j|
 \le\sqrt{\operatorname{Var}A_j}.
$$
At the deterministic times the coordinates are independent Poisson variables. Combining the couplings proves (6), and (2) and (5) give the TV estimate in (1).

## Variance and Gaussian regime

The predictable quadratic variation of the martingale of centered births $Y_j$ is
$$
 \langle Y_j\rangle=\sum_t\left[
 b_j(s_t)+2\Pr(B_{t,j}=2\mid s_t)-b_j(s_t)^2\right].
$$
Its expectation is $M_j(1+O(H_J^{-1}))$ by (5). For $j\ne k$ the absolute value of the predictable cross variation is bounded by $\sum_t[d(s_t)+b(s_t)^2]$ because simultaneous births of two distinct target sizes require two target children. Cauchy–Schwarz and (2) show that replacing $Y_j$ by $N_{n,j}-M_j=Y_j+(A_j-M_j)$ perturbs a normalized covariance entry by $O(H_J^{-1})$. This gives the first two estimates in (1).

When $\mu\to\infty$, (2) gives $A_j/M_j\to1$ in $L^2$. The normalized conditional quadratic variations thus tend in probability to one on the diagonal, with off-diagonal entries tending to zero by (5). Each individual birth increment is bounded by two in magnitude. The conditional Lindeberg condition for any fixed linear combination after division by the respective $\sqrt{M_j}$ follows from $\min M_j\to\infty$. The martingale central limit theorem and Cramér–Wold give the independent Gaussian vector. Equation (2) makes every normalized compensator error vanish in $L^2$. Finally (4) gives $M_j=n\phi_j+o(1)$ uniformly for $n\ge8j$, from which the displayed Poisson means at the transition follow using $\log j\sim\tfrac12\log n$. [Martingale central limit theorem, Theorem 4](https://galton.uchicago.edu/~lalley/Courses/383/Lindeberg.pdf)

## Numerical verification and scope

At 64 leaves, the joint counts of sizes 7 and 8 have total variation distance in $[0.170038842910,0.170038842911]$ from independent Poisson variables with the exact means. At 128 leaves the corresponding interval for sizes 14 and 15 is $[0.103136119303,0.103136119304]$. At 512 leaves sizes 35 and 36 have finite correlation in $[0.142179921906,0.142179921907]$. These comparisons use different target sizes at each host and establish no monotonicity in host size.

The primary program evaluates (6) from tagged-leaf occupations and the conditional split innovations. The independent program uses root recursions for the raw moments of additive counts and clocks. It also computes exact rational joint distributions at two finite hosts and checks their total variation against the complete product-Poisson law, including the mass outside the tree's support. For probabilities $p$ of a finite tree count, this uses $d_{\rm TV}=1-\sum_{p(x)>0}\min(p(x),q(x))$. Both programs enclose transcendental operations with FLINT/Arb. [Finite witnesses](./results/growing-counts.json) · [Independent verification and finite TV](./results/growing-verification.json)

~~~sh
python -m pip install -r requirements.txt
python growing_counts.py replay-growing.json
python verify_growing_counts.py replay-growing.json > replay-growing-check.json
cmp replay-growing.json results/growing-counts.json
cmp replay-growing-check.json results/growing-verification.json
~~~

The limit is for a fixed number of comparable growing sizes. The asymptotic TV estimate can exceed one at finite hosts. Formula (6) can be computed for any fixed case and intersected with $[0,1]$. The proofs of the probability limits and the signed occupation input are written mathematics awaiting human review. The existing Lean file checks lemmas for the fixed-scale count profile. [Primary program](./growing_counts.py) · [Independent verifier](./verify_growing_counts.py)

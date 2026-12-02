# Independent width fluctuations at separated heights of one cladogram

Consider the discrete critical beta-splitting tree with $n$ leaves, drawn with each vertex at the height of its descendant subtree. The width $W_n(h)$ counts vertical edges crossing $(h,h+1)$. Write $\sigma_h^2=\operatorname{Var}W_n(h)$, $w_h=\lim_{n\to\infty}\mathbb E W_n(h)/n$, and $\alpha=1/\sqrt{C_{\rm ht}}$, where $C_{\rm ht}$ is the leading constant for maximum height on the $\log^2 n$ scale. All coordinates below are measured on the **same** random tree. [Drawing convention and Open Problem 15](https://arxiv.org/html/2303.02529v3#S6.SS1) · [Maximum height](https://arxiv.org/abs/2609.14329)

**Theorem.** Fix $d\ge2$ and $\eta>0$. Let $h_1,\ldots,h_d$ be integer levels and $q_i=\alpha\sqrt{h_i}/\log n$. Suppose $\eta\le q_1$, $q_d\le1-\eta$ and $q_{i+1}-q_i\ge\eta$. With $Z_i=(W_n(h_i)-nw_{h_i})/\sigma_{h_i}$ and $\Phi$ the standard normal distribution function, there is a $c=c(d,\eta)>0$ such that, uniformly over all such levels,

$$
\sup_{x\in\mathbb R^d}\left|\mathbb P(Z_i\le x_i,\ 1\le i\le d)
-\prod_{i=1}^d\Phi(x_i)\right|=O_{d,\eta}(n^{-c}),\qquad
\max_{i<j}|\operatorname{Corr}(W_n(h_i),W_n(h_j))|=O_{d,\eta}(n^{-c}).
$$

In particular, at any fixed distinct fractions $0<x_1<\cdots<x_d<1$ of $C_{\rm ht}\log^2 n$, the individually standardized widths converge jointly to independent standard normals. At a quarter and a half of the leading height, for example, the two unstandardized widths are nested counts with different means and fluctuation scales. Their standardized fluctuations become independent. A companion argument covers nearby heights with a Gaussian approximation using their actual finite covariance. Their limiting correlation remains open. Shmalo's length theorem and the fixed-coordinate profile theorem use a different normalization. The one-coordinate rising-level theorem supplies the localization used below. [Shmalo](https://zenodo.org/records/23329419) · [Fixed profile](./fluctuations.md) · [Rising-level localization](./moving-clt.md) · [Nearby levels](./nearby-levels.md)

## 1. One level conditional on its exposed branches

Fix $0<\epsilon<\eta/12$. For coordinate $i$ use the dyadic cutoffs $l_i,m_i$ of the one-level proof, rounding $e^{(\alpha-\delta)\sqrt{h_i}}$ down and $e^{(\alpha+\delta)\sqrt{h_i}}$ up to powers of two. Choose $\delta>0$ sufficiently small for the one-level estimates uniformly in the stated range and for

$$
l_i\ge \tfrac12 n^{q_i-\epsilon},\qquad m_i\le 2n^{q_i+\epsilon}.
$$

In particular $m_i<l_j$ for $i<j$ and large $n$. Let $F_i$ count internal clades of sizes in $(l_i,m_i]$ whose height exceeds $h_i$. Put $U_i=(F_i-\mathbb E F_i)/\sigma_{h_i}$. Stop the splits at the first blocks of at most $m_i$ leaves and let $\mathcal B_i$ specify their upper tree and leaf counts. Conditional on $\mathcal B_i$, the blocks have independent beta-splitting shapes at their indicated sizes. The localized count $F_i$ is the sum of its counts within these blocks.

The preceding variance and localization theorems give, with some $a>0$ uniform here and $n$ sufficiently large,

$$
\sigma_{h_i}=n^{(1-q_i)/2+o(1)},\qquad
\|Z_i-U_i\|_2=O(n^{-a}),\qquad
\|\mathbb E(U_i\mid\mathcal B_i)\|_2=O(n^{-a}).                    \tag{1}
$$

The uniform exponent for $\sigma_{h_i}$ follows from the upper variance bound for every fixed tail exponent below $\alpha$ and the lower bound at clade sizes $k_h$ with $\log k_h/\sqrt h\to\alpha$. Here $\sqrt{h_i}$ is comparable to $\log n$ and $n\ge3k_{h_i}$. The mean error $\left|\mathbb E W_n(h)-nw_h\right|=O(\log(n+1))$ is included in (1). [Growing-level variance bounds, §§1–3](./moving-width.md) · [Localization, equations (1)–(5)](./moving-clt.md)

We need the following conditional form of the one-coordinate approximation. For a bounded, three-times differentiable test function with bounded first and third derivatives and a standard normal $N$,

$$
\mathbb E\left|\mathbb E(f(U_i)\mid\mathcal B_i)-\mathbb E f(N)\right|
\le C n^{-a}\big(\|f'\|_\infty+\|f'''\|_\infty\big).              \tag{2}
$$

To see this, let $v$ be the conditional variance of $U_i$ and $B_4$ the sum of conditional fourth moments of its individually centered, normalized block summands. Equations (3)–(5) of the one-coordinate proof give $\mathbb E(v-1)^2=O(n^{-a'})$ and $\sup_{\mathcal B_i}B_4=O(n^{-a'})$ for some $a'>0$. Conditional replacement of each summand by a normal of the same variance costs at most $C\|f'''\|_\infty\sqrt{vB_4}$ by Taylor expansion. Changing the resulting normal to $N$ costs at most $\|f'\|_\infty\big(|\mathbb E(U_i\mid\mathcal B_i)|+\mathbb E|N|\,|\sqrt v-1|\big)$. Use $|\sqrt v-1|\le|v-1|$ and (1), then decrease $a$ as needed. This proves (2) in mean absolute conditional error.

## 2. The influence of a lower block on a higher clade

Fix $i<j$. All candidate clades for $F_j$ have more than $m_i$ leaves, so the skeleton $\mathcal B_i$ identifies them before the lower shapes are sampled. Write $A_j$ for their number. For a candidate $u$ and a boundary block $B$ below it, write $d(u,B)$ for their graph distance. Conditional on $\mathcal B_i$,

$$
D(u)=\max_{B\text{ below }u}\{d(u,B)+D(B)\}.
$$

The candidate is tall if any one of the independent block events $d(u,B)+D(B)>h_j$ occurs. Write $p_B$ for their probabilities, with $p_B=0$ for blocks outside $u$. Replace a single block $B$ by an independent copy of the same size. The probability that the tall indicator changes is $2p_B(1-p_B)\prod_{C\ne B}(1-p_C)$. Summing over $B$ gives

$$
2\Big(\prod_C(1-p_C)\Big)\sum_B p_B\ \le\ 2/e,                    \tag{3}
$$

because $t e^{-t}\le1/e$ for $t\ge0$. If a replacement makes a tall clade short, all its original above-threshold paths passed through the replaced block. There may be several such paths within that block. The accompanying Lean proof shows that every such single-block change must hit a chosen block on a longest path. [Kernel lemma, downward_pivot_is_highest](./Width.lean)

Denote single-block replacement by a superscript $(B)$. For fixed old and new shapes, all changed indicators in $F_j$ move in the same direction, given by the change in $D(B)$. Summing (3) over candidates gives

$$
\sum_B\mathbb E(|F_j-F_j^{(B)}|\mid\mathcal B_i)\le (2/e)A_j,\qquad
\mathbb E A_j\le C n(1+\log n)^2/l_j.                            \tag{4}
$$

The second bound follows by counting descendant leaf incidences. In any tree of height $D_n$, the sum of internal clade sizes is at most $nD_n$. Every candidate has size greater than $l_j$ and $\mathbb ED_n=O((1+\log n)^2)$. Nested candidate clades are allowed in both inequalities.

## 3. Separating a lower fluctuation from higher ones

For independent blocks, let $\operatorname{osc}_B H$ bound the absolute change in $H$ when only block $B$ changes. Conditional on a fixed skeleton the Doob martingale differences of $H$ and $G$, in any one fixed ordering of the blocks, give

$$
|\operatorname{Cov}(H,G\mid\mathcal B_i)|
\le\sum_B \operatorname{osc}_B H\,
          \mathbb E(|G-G^{(B)}|\mid\mathcal B_i).                   \tag{5}
$$

Indeed the covariance is the sum of the expected products of the corresponding differences. A difference for $H$ is bounded by its block oscillation. A difference for $G$ is the conditional expectation, given the blocks exposed so far, of $G-G^{(B)}$ with the remaining blocks integrated out. All variables have finite support for each $n$.

To obtain a useful oscillation for the lower count, cap its contribution in each boundary block at $K_i=C_R(m_i/l_i)(1+\log n)^2$. Each uncapped count is at most $(m_i/l_i)D(B)$ by the same incidence bound. The tagged-leaf height bound $\mathbb P(D_n>t)\le n^2 e^{-t/H_n}$ allows $C_R$ to be chosen so that the probability any cap acts is at most $n^{-R}$. Every $D(B)\le D_n$, and the total count is at most $n$. Thus the variable $\widetilde U_i$ formed from capped counts with the original deterministic center differs from $U_i$ in $L^2$ by at most $n^{1-R/2}/\sigma_{h_i}$. Take $R=12$. Its oscillation per block is at most $K_i/\sigma_{h_i}$. [Tagged-leaf tail and block-count estimate](./fluctuations.md)

Let $G=\prod_{j>i}g_j(U_j)$ for functions bounded in absolute value by one with Lipschitz constants $L_j$. By telescoping the product, multiplying (4) by $L_j/\sigma_{h_j}$ and using (5), we obtain

$$
\mathbb E|\operatorname{Cov}(f(\widetilde U_i),G\mid\mathcal B_i)|
\le C\|f'\|_\infty\sum_{j>i} L_j\,
 \frac{K_i\,n(1+\log n)^2}{l_j\sigma_{h_i}\sigma_{h_j}}.          \tag{6}
$$

Each fraction on the right is at most $n^{3\epsilon-(q_j-q_i)/2+o(1)}$, uniformly. Our choice of $\epsilon$ makes this polynomially small. Removing the cap in (6) costs at most $2\|f'\|_\infty\|\widetilde U_i-U_i\|_1$. For ordinary covariance use $H=\widetilde U_i$, $G=U_j$ in (5). The same fraction in (6) bounds the expected absolute conditional covariance. The cap error is bounded by Cauchy–Schwarz since $\|U_j\|_2=O(1)$. The covariance of the two conditional means is $O(n^{-a})$ by (1) and conditional contraction. This proves the correlation assertion after using (1) to return to the true widths.

## 4. Joint law and the maximum over observation heights

For functions $f_i$ bounded in absolute value by one, take $G=\prod_{j>i}f_j(U_j)$. Equations (2) and (6) control the conditional covariance term and the conditional-mean term in

$$
\mathbb E[f_i(U_i)G]-\mathbb E f_i(N)\,\mathbb EG.
$$

Apply the identity successively from the lowest remaining coordinate to the highest. For each half-line take upper and lower smooth indicator approximations of transition width $t\in(0,1)$, with derivatives of order one and three bounded by $C/t$ and $C/t^3$. The Gaussian mass of each transition is $O(t)$ uniformly over its location. Returning to $Z$ from $U$ costs $O_d(n^{-a}/t)$ by (1). The total rectangle error is bounded by $C_d(t+n^{-b}t^{-3})$ for some $b=b(d,\eta)>0$, absorbing the two first derivatives in (6). Taking $t=n^{-b/4}$ proves the theorem.

One consequence concerns the variation visible across heights. On every closed interval $[x_0,x_1]\subset(0,1)$ of positive length, the supremum of the individually standardized widths at $h=\lfloor x C_{\rm ht}\log^2 n\rfloor$ tends to $+\infty$ in probability. The infimum tends to $-\infty$ in probability. Indeed choose any fixed $d$ distinct fractions in that interval. For fixed $M$ the limiting probability that all $d$ fluctuations are at most $M$ is $\Phi(M)^d$. Let $d$ increase after taking the limit in $n$. Use the corresponding upper orthant for the infimum. In particular these standardized profiles are not tight in the uniform norm or in the usual Skorokhod $J_1$ topology on the interval, since a compact set in either topology is bounded in supremum norm. The proof gives neither a speed for the extrema nor an extreme-value distribution.

## 5. Exact finite checks

On an eight-leaf skeleton with two four-leaf boundary blocks, a block has height three with probability $8/11$. Count tall four-leaf clades at level two and tall eight-leaf clades at level three. The lower count is the sum of two independent Bernoulli indicators. The upper count is one if either indicator is one. The two size ranges are disjoint, yet their conditional covariance is $144/1331$. This example exhibits the dependence dealt with by (3)–(6).

For a separate mixed-moment check let $Y_h$ be the count of all tall internal clades, $S_h$ the sum of the child counts and $I_h$ the tall-root indicator. Then $Y_h=S_h+I_h$ and $W_h=S_h+2I_h$. For $h\le k$, $I_hI_k=I_k$ and $I_h S_k=S_k$. Write $F_n(u)=\mathbb P(D_n\le u)$ and $b_n(h,u)=\mathbb E[Y_h\,1_{\{D_n\le u\}}]$. The latter vanishes for $u\le h$ or $n=1$. For $u>h$ and $n\ge2$ it equals

$$
F_n(u)-F_n(h)+\sum_{i+j=n}q(n,i)
\{b_i(h,u-1)F_j(u-1)+F_i(u-1)b_j(h,u-1)\}.
$$

Thus $\mathbb E[S_h I_k]=\mathbb E S_h-b_n(h,k)+F_n(k)-F_n(h)$. Conditional independence of the children gives $\mathbb E[S_h S_k]$ from the two child mixed moments and the two cross products of their means. Expanding $Y_hY_k$ and $W_hW_k$ now computes their expectations for arbitrary $n,h,k$. The script checks 220 width cross moments against direct enumeration of 6,918 ordered trees through ten leaves. Independently, it resamples subtrees on 1,442 finite skeletons, checks 7,334 individual block influences and the conditional covariance bound, and recovers the eight-leaf example. Of those skeletons, 768 have nonzero conditional covariance. These finite checks and the structural Lean lemma support the written probability proof. Human review of the limiting argument remains necessary. [Exact output](./joint-level-checks.json) · [Runnable code](./check_joint_levels.py)

~~~sh
python check_joint_levels.py | cmp - joint-level-checks.json
~~~

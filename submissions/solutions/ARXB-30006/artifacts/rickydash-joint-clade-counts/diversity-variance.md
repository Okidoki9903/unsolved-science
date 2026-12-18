# How much does clade-size diversity fluctuate between model trees?

Let $D_n$ count the distinct internal clade leaf counts represented in one discrete critical beta-splitting tree with $n$ leaves, including its root. There are constants $0<c<C<\infty$ such that, for all sufficiently large $n$,
$$
 c\,\frac{\sqrt n}{(\log n)^{3/2}}
 \ \le\ \operatorname{Var}D_n\ \le\
 C\sqrt n\,(\log n)^3 .                                                   \tag{1}
$$
In particular its standard deviation is $n^{1/4+o(1)}$. For every fixed $p\ge2$, the centered $L^p$ norm has the same power exponent. The mean is of order $\sqrt{n\log n}$. At 256 leaves that mean is 47.42052 and the standard deviation is 3.78094. The exact logarithmic factor, a limiting variance constant and a central limit theorem remain open.

Aldous and Janson's Open Problem 9 concerns joint clade-size counts. The earlier size-spectrum law gave $L^p$ convergence of diversity after division by its first-order scale. Its mean expansion does not quantify the centered fluctuations. Karlin's infinite-urn variances and the Poissonized identity for independent boxes provide comparisons. Here ancestor and descendant clades share leaves. The estimates below retain that dependence. The model has no fitted parameters or empirical dataset. [Original tree question](https://arxiv.org/html/2303.02529v3#S4.SS8) · [Mean and spectrum](./size-spectrum.md) · [Mean correction](./diversity-correction.md) · [Karlin](https://doi.org/10.1512/iumj.1968.17.17020) · [Independent-urn variance](https://doi.org/10.1214/07-PS092)

## Small sizes are all represented with polynomially high probability

Put $H_s=\sum_{k=1}^s1/k$, $z=\zeta(2)$, $\phi_j=H_{j-1}/[zj(j-1)]$ and $L=\log n$. Let $N_{v,j}$ count size-$j$ clades in a tree on $v$ leaves, and let $T_{n,m}$ count all clades larger than $m$. We use the following inputs from the earlier proofs.

- For $v\ge8j$, $M=\mathbb E N_{v,j}\ge v\phi_j$ and $\operatorname{Var}N_{v,j}\le B M$ for an absolute $B$. Thus Cauchy–Schwarz gives $\Pr(N_{v,j}>0)\ge M/(B+M)\ge c_0\min(1,v\phi_j)$. [Count estimates](./growing-counts.md) · [Uniform signed mean](https://github.com/RickyDash/unsolved-science/blob/be3e550231dd11ebc9f5be669be02800e30e3e20/submissions/solutions/ARXB-30006/artifacts/rickydash-uniform-occupation/proof.md)
- For $1\le m<n$, $\mathbb E T_{n,m}\le nH_m/m$. More generally $\Pr(T_{n,m}\ge k\lceil2nH_m/m\rceil)\le2^{-k}$ and $\|T_{n,m}\|_q\le C_q nH_m/m$ for $q\ge1$. This follows by exposing only components larger than $m$. At each block boundary conservation of leaves gives the same upper bound on the conditional remaining work. [Stopping-line proof](./size-spectrum.md)

For every fixed $A>0$ there exists $b_A>0$ such that, with $J=\lfloor b_A\sqrt n\rfloor$,
$$
 \Pr(\text{some size }2\le j\le J\text{ is absent})=O_A(n^{-A}).          \tag{2}
$$
To see this, stop splitting when each remaining component has at most $m=\lfloor n/(K L)\rfloor$ leaves. There are $Q=1+T_{n,m}$ remaining components. Their sizes sum to $n$. The bound above gives $\Pr(Q>n/(16J))\le C\exp[-c n/(J K L^2)]$, smaller than every fixed inverse power for fixed $K,b_A$. On the complementary event the components smaller than $8J$ contain at most $n/2$ leaves. Given the cut, the larger remaining trees evolve independently. Since $\min(1,v\phi_j)\ge v\min(1/m,\phi_j)$ for $v\le m$, their chance of jointly missing $j$ is at most
$$
 \exp[-(c_0/2)\,n\min(1/m,\phi_J)].
$$
The sequence $\phi_j$ decreases. Also $n/m\ge K L$ and $n\phi_J\sim L/(2z b_A^2)$. Choose $K$ large and $b_A$ small so the last display is at most $n^{-A-2}$ for all sufficiently large $n$. Summation over $j$ gives (2).

## Upper bound by revealing splits

For an integer $v\ge1$ write $p_v(j)=\Pr(N_{v,j}=0)$, equal to one for $j>v$. The single-coordinate comparison, with the finite mean replaced by $v\phi_j$, gives for $v\ge8j$
$$
 |p_v(j)-e^{-v\phi_j}|\le C\left(v H_j^4/j^3+H_j/j\right).               \tag{3}
$$
This uses the previous signed occupation estimate and compensated split comparison. The scalar bound also follows from the single-target case of the joint-absence estimate. [Compensated comparison](./diversity-correction.md) · [Joint-absence estimate (3)](./gap-limit.md)

For $1\le u\le v\le n$, $v\ge J$, define $R_u=\sum_{j=J}^n |p_u(j)-e^{-u\phi_j}|$. Uniformly,
$$
 R_u\le C\big[L(1+\log(v/J))+vL^4/J^2\big].                              \tag{4}
$$
On $J\le j\le u/8$, sum (3) and use $\sum_{j\ge J}j^{-3}=O(J^{-2})$. For $j>u/8$, bound by $\Pr(N_{u,j}>0)+u\phi_j$. The first sum is at most the expected number of clades larger than $\lfloor u/8\rfloor$, which is $O(L)$ (handle $u<16$ directly). The second sum is $O(L)$ since $\sum_{j\ge k}\phi_j=O(H_k/k)$ for $k\ge2$ and $k=\max(J,\lfloor u/8\rfloor+1)$. This proves (4) even when one child is very small.

Reveal splits in any fixed exploration rule based only on the exposed tree. The unresolved components are conditionally independent. Track the conditional expectation of the number $D_{\ge J}$ of represented sizes at least $J$. For each previously unrepresented size $j$, the conditional probability of continued absence is a product of the remaining components' $p$ values. Splitting a component of size $v$ into $i,k$ changes its factor from $p_v(j)$ to $p_i(j)p_k(j)$ for $j\ne v$. At $j=v$ presence is already certain because the component's leaf count is known. Previously exposed occurrences also give zero change. Other component factors are bounded by one. For $v<J$ the martingale increment is zero. For $v\ge J$, use $i+k=v$ and $e^{-i\phi_j}e^{-k\phi_j}=e^{-v\phi_j}$. The increment in absolute value is at most $R_i+R_k+R_v$, bounded by three times (4).

Partition the contributing vertices by $k_r=2^rJ\le v<2k_r$, $r\ge0$, $k_r\le n$. Their count is at most $T_{n,k_r-1}$. For every fixed $p\ge2$, the discrete martingale square-function inequality and Minkowski's inequality give
$$
 \begin{aligned}
 \|D_{\ge J}-\mathbb E D_{\ge J}\|_p^2
 &\le C_p\left\|\sum_t|\Delta_t|^2\right\|_{p/2}\\
 &\le C_p\sum_{k_r\le n}\frac{nL}{k_r}
 \left[L^2(1+r)^2+\frac{k_r^2L^8}{J^4}\right]\\
 &\le C_p\left[\frac{nL^3}{J}+\frac{n^2L^9}{J^4}\right].                \tag{5}
 \end{aligned}
$$
For $p=2$ the first step is simply orthogonality of the conditional-mean increments. The two sums use $\sum(1+r)^2/2^r<\infty$ and $\sum_{k_r\le n}k_r\le 2n$. Below $J$, the difference from the deterministic number of possible sizes is bounded by $J$ times the indicator in (2). Choose $A>p$ there. Its centered $L^p$ norm is $O_p(J n^{-A/p})$. Substituting $J=\lfloor b_A\sqrt n\rfloor$ in (5) proves the upper half of (1) and its $L^p$ extension. Here and below the constants can depend on a fixed $p$. [Discrete martingale inequalities, Burkholder](https://doi.org/10.1214/aoms/1177699141)

## Lower bound by changing two pendant leaves

Fix any collection of even integers $v\ge6$. There are two local arrangements at a root with $v$ leaves. In the first it has a child of size two and a child of size $v-2$. In the second it has a leaf and a size-$(v-1)$ child that itself splits into a leaf and a child of size $v-2$. If either arrangement occurs at a selected root, keep the root and the entire $v-2$ subtree, and hide the choice and the corresponding side orientations. At ordinary roots retain the split and continue. This is a partition of trees into classes: once a switch is hidden, the only omitted intermediate sizes are $2$ and the odd value $v-1$. Neither can be another selected root. Recognizing an ordinary even root cannot depend on a decision inside a hidden switch: recognition inspects child sizes, and inspects the split of a child only when that child has odd size $v-1$. A retained subtree always keeps its size. One may retain left–right order everywhere else.

The oriented split probability is $q_v(i)=v/[2H_{v-1}i(v-i)]$. At each hidden choice its unconditional weights, summing over its orientations, are
$$
 A_v=2q_v(2)=\frac{v}{2(v-2)H_{v-1}},\qquad
 B_v=4q_v(1)q_{v-1}(1)=\frac{v}{(v-2)H_{v-1}H_{v-2}} .
$$
By factorization of split weights the choices are independent conditional on the retained tree, with chain probability $\theta_v=B_v/(A_v+B_v)$. Each changes only the presence of size $v-1$ in global diversity. Size two occurs in every binary tree on at least two leaves. If $g_v$ choices at size $v$ remain and the rest of the tree does not force $v-1$, its conditional presence probability is $1-(1-\theta_v)^{g_v}$. The conditional variance of diversity is the sum of these Bernoulli variances over $v$, since different sizes depend on disjoint sets of choices. [Finite support identity](./DiversityVariance.lean)

Let $U_{n,v}$ be the probability of exactly one size-$v$ clade and no size-$(v-1)$ clade outside it. This event can be determined while leaving the interior of every size-$v$ block unexplored: expose the remaining components fully, then count the stopped blocks. Thus the chance that this event holds and the sole block has one of the two arrangements is $U_{n,v}(A_v+B_v)$. Such retained trees contribute $\theta_v(1-\theta_v)$ from this size. Total variance therefore gives the finite lower bound
$$
 \operatorname{Var}D_n\ge\sum_{v\ {\rm selected}} U_{n,v}
                     \frac{A_v B_v}{A_v+B_v}.                              \tag{6}
$$

Choose all even $v$ in $[\sqrt{nL},2\sqrt{nL}]$. Uniformly there, $U_{n,v}\ge\Pr(N_{n,v}=1,N_{n,v-1}=0)\ge c_1>0$ for large $n$. Indeed the two count means stay in a compact subinterval of $(0,\infty)$, and the earlier growing-coordinate theorem gives $O(1/H_{v-1})$ total variation error to independent Poisson counts, including adjacent sizes. The independent probability is $M_{n,v}\exp[-M_{n,v}-M_{n,v-1}]$. Also $A_v B_v/(A_v+B_v)\asymp L^{-2}$. Summing over order $\sqrt{nL}$ even sizes proves (1). Monotonicity of $L^p$ norms supplies the same lower bound for their squares when $p\ge2$. A subsequent concentration argument gives the same power exponent for typical deviations and fixed quantile widths. The normalized limit distribution remains open. [Typical fluctuations](./diversity-concentration.md) [Uniform adjacent-coordinate theorem](./growing-counts.md) · [Primary fixed-size theory](https://arxiv.org/abs/2505.24821)

## Finite variance and reproduction

The first program computes avoidance probabilities for each singleton and each pair of internal sizes with nonconstant presence. For their indicator covariances it uses $p_n(\{j,k\})-p_n(j)p_n(k)$. The diagonal sums the individual Bernoulli variances. Each off-diagonal column below includes both orders of a pair. The last column uses (6) with all even $6\le v\le n$.

| Leaves | Diversity variance | Diagonal | Adjacent | Other pairs | Lower bound (6) |
|---:|---:|---:|---:|---:|---:|
| 64 | 4.844355 | 8.226273 | 1.708323 | −5.090241 | 0.250390 |
| 128 | 8.438910 | 13.201569 | 3.153240 | −7.915900 | 0.286921 |
| 256 | 14.295499 | 20.418824 | 5.143883 | −11.267208 | 0.341411 |

The previously reported variances stopped at 64 leaves. The primary enclosures have width at most $10^{-9}$ in the displayed model units. An independent calculation uses the raw split weights and inclusion–exclusion for the second moment. Its binary64 error budget uses outward rounding and the positive-sum bound documented in the [first-gap replay](./gap-limit.md). It recomputes 41,897 singleton and pair voids. For the 218 terms in (6), the first program stops as soon as a $v$-clade is encountered. The second counts exactly one $v$ while requiring absence of $v-1$ in the entire tree, then divides by $1-2q_v(1)$, the chance that a size-$v$ root misses $v-1$ inside. Exact rational enumeration verified the conditional means and variances on 1,345 retained classes from 2,751 unordered shapes at 8, 10, 12 and 14 leaves, including classes with multiple switches for one size. Lean checks the local support identity and conservation of leaf count. The asymptotic and martingale arguments are written proofs for expert review. [Certificate](./results/diversity-variance.json) · [Independent receipt](./results/diversity-variance-verification.json)

~~~sh
python -m pip install -r requirements.txt
python diversity_variance.py > variance-replay.json
cmp variance-replay.json results/diversity-variance.json
python verify_diversity_variance.py variance-replay.json > variance-check.json
cmp variance-check.json results/diversity-variance-verification.json
lean DiversityVariance.lean
~~~

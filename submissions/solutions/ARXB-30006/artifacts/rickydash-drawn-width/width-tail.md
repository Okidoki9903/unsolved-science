# How quickly the limiting cladogram narrows

Let $D_n$ be the **number of edges** on the longest root-to-leaf path in the discrete critical beta-splitting tree with $n$ leaves. In the drawing of Aldous and Janson, vertices are placed at the height of their own subtree. The limiting width per leaf across $(h,h+1)$ is $w_h=\mathbb P(D_K>h)$, where $K$ is an independent internal fringe size with law

$$
\mathbb P(K=k)=f_k=\frac{H_{k-1}}{\zeta(2)k(k-1)},\qquad k\ge2.
$$

First the leaf count tends to infinity at each fixed level to define $w_h$. This paper then takes $h\to\infty$ through integer levels. All logarithms are natural. [Drawing convention and Open Problem 15](https://arxiv.org/html/2303.02529v3#S6.SS1) · [Derivation of the width formula](./proof.md)

**Theorem.** Put $\kappa(\theta)=\psi(\theta)+\gamma$ and $v_*=\max_{\theta>1}\kappa(\theta)/\theta$, with maximizer $\theta_*$. Then

$$
\lim_{h\to\infty}\frac{-\log w_h}{\sqrt h}
=\alpha:=\sqrt{2v_*}=\frac{1}{\sqrt{C_{\rm ht}}},\qquad
1.01247627<\alpha<1.01247628 .
$$

Here $C_{\rm ht}$ is Ma's constant for the height of a large tree of fixed size. The nodes contributing to the high-level width have a characteristic size. Conditional on $D_K>h$, both $\log K/\sqrt h\to\alpha$ and $D_K/h\to1$ in probability.

The first-order height law gives a lower bound on $w_h$ from typical large trees. An upper bound must also integrate the contribution of exceptionally deep trees with fewer leaves. We obtain this bound using the fragmentation representation in Ma's proof and a uniform probability estimate. [Ma, Theorem 1.1 and §2](https://arxiv.org/html/2609.14329v1)

## 1. An envelope for fragment masses

Use the homogeneous interval fragmentation $\mathcal I_t$ and independent uniform labels $U_1,U_2,\ldots$ of Ma's Lemma 2.1. A fragment has mass equal to its interval length. For $\theta>1$ and a uniform point $U$ independent of the fragmentation, conditioning on the current intervals gives

$$
\mathbb E\sum_{I\in\mathcal I_t}|I|^\theta
=\mathbb E|\mathcal I_t(U)|^{\theta-1}=e^{-\kappa(\theta)t}.
$$

The last equality uses the Laplace exponent of the tagged log mass. Conditional on the fragments at time $t$, their descendants evolve as rescaled copies of the initial fragmentation. The preceding identity and conditional summation of nonnegative terms therefore make $Z_\theta(t)=e^{\kappa(\theta)t}\sum_I |I|^\theta$ a nonnegative mean-one martingale. [Branching property and tagged Laplace exponent, Ma §2.1 and Lemma 2.6](https://arxiv.org/html/2609.14329v1#S2)

Write $v=\kappa(\theta)/\theta>0$ and $A_\theta=e^v\sup_{m\in\mathbb N_0} Z_\theta(m)^{1/\theta}$. For $t\in[m,m+1)$, every fragment descends from a fragment at time $m$. Its mass is consequently at most $A_\theta e^{-vt}$. The martingale maximal inequality on finite integer grids and monotone passage to the supremum imply

$$
\mathbb P(A_\theta\ge y)\le\min(1,e^{\theta v}y^{-\theta}),\qquad
\mathbb E A_\theta^p<\infty\quad (0<p<\theta).
$$

This random prefactor depends only on the fragmentation. Its finite moments quantify the rare delays in the decay of the largest mass.

## 2. A uniform bound for an over-height tree

Fix constants $B,R>0$ and $\eta\in(0,1/2)$. Set $s=\sqrt h$ and allow any integer $2\le n\le e^{Bs}$. For all sufficiently large $h$, uniformly over these $n$,

$$
\mathbb P(D_n>h)\ \le\
\mathbb P\!\left(nA_\theta\ge e^{a_\eta s}\right)
+O_{B,R}(e^{-Rs})+e^{-c_\eta h},\qquad
a_\eta=\sqrt{2v(1-2\eta)}. \tag{1}
$$

To prove this, first bound the number $N_n(I)$ of labels in *every* interval $I$. For a dyadic cell of width $u$, the count $X$ is binomial of mean $\mu=nu$. Its moment generating function gives $\mathbb P(X>2\mu+Ls)\le \exp((e-1-2)\mu-Ls)\le e^{-Ls}$. Use the dyadic levels $0$ through $j_n=\lceil3\log_2 n\rceil$. Together they have at most $4n^3$ cells. With $L=3B+R+1$, a union bound makes the probability of any violation at most $4e^{-(R+1)s}$. An interval at least as long as the finest mesh meets at most two cells of a mesh with width in $[|I|,2|I|)$. A shorter interval meets at most two finest cells, each of mean at most one. Labels on grid boundaries form a null event. It follows that $N_n(I)\le C_{B,R}(n|I|+s+1)$ for all intervals on this event. Thus, whenever $N_n(I)\ge2$,

$$
H_{N_n(I)-1}\le \log_+(n|I|)+C'_{B,R}\log(s+2),\qquad
\log_+(x)=\max(0,\log x).
$$

Indeed $H_{m-1}\le1+\log m$ and $z+s+1\le\max(1,z)(s+2)$. We chose the error probability as a function of $h$ so that the estimate still works for small $n$ in the final mixture.

Let $T_n$ be the continuous time by which all sampled labels are singletons. Two labels remain together at time $t$ with probability $e^{-t}$. Consequently $\mathbb P(T_n>(2B+R+1)s)\le\binom n2 e^{-(2B+R+1)s}\le e^{-(R+1)s}$. For a given leaf, integrate $H_{N_n(I_t)-1}$ up to its isolation time. This integral equals the sum along its ancestral path of the clade lifetimes multiplied by their split rates. Conditional on the discrete labeled tree these rescaled lifetimes are independent exponential random variables of mean one. Denote the maximum of the rescaled path lengths by $\widetilde D_n$. On the two good events, the mass envelope gives

$$
\begin{aligned}
\widetilde D_n
&\le \int_0^\infty(\log(nA_\theta)-vt)_+\,dt+C''_{B,R}s\log(s+2)\\
&=\frac{\log^2(nA_\theta)}{2v}+C''_{B,R}s\log(s+2).
\end{aligned}
$$

Here $A_\theta\ge1$. The bound holds for all leaves at once. [Rescaled lifetimes, integral identity and time-height bound, Ma §2.2](https://arxiv.org/html/2609.14329v1#S2.SS2)

Choose the deepest leaf using only the discrete tree, breaking ties by least label. If $d=D_n>h$, the rescaled length of this single path has the $\operatorname{Gamma}(d,1)$ law conditional on the tree. Its probability of being at most $(1-\eta)h$ is at most $\exp[-d(-\eta-\log(1-\eta))]$. Thus the event $D_n>h$, $\widetilde D_n<(1-\eta)h$ has probability at most $e^{-c_\eta h}$ with $c_\eta=-\eta-\log(1-\eta)>0$. Finally $C''s\log(s+2)\le\eta h$ for large $h$. The last display forces $\log(nA_\theta)\ge a_\eta s$ whenever $\widetilde D_n\ge(1-\eta)h$ on the good events. This proves (1). The union bound combines the error probabilities even when these events are dependent.

## 3. Averaging over the clade size

The exact fringe tail is

$$
\mathbb P(K>k)=\frac1{\zeta(2)}
\left(\frac{H_k}{k}+\sum_{j>k}\frac1{j^2}\right)
\sim\frac{\log k}{\zeta(2)k}.
$$

In particular $\mathbb E K^p<\infty$ for $0<p<1$. Take $\theta=\theta_*$, and choose $B,R>\alpha$. Use (1) for $K\le e^{Bs}$ and bound the remaining probability by $\mathbb P(K>e^{Bs})=\exp[-Bs+o(s)]$. Independence of the size $K$ and the fragmentation allows the product estimate

$$
\mathbb P(KA_{\theta_*}\ge e^{a_\eta s})
\le\mathbb E K^p\,\mathbb E A_{\theta_*}^p\,e^{-p a_\eta s}.
$$

Since $\theta_*>1$, we can take $p\uparrow1$ and $\eta\downarrow0$. Formula (1) now yields $\liminf(-\log w_h)/s\ge\alpha$.

For the reverse bound fix $b>\alpha$. Ma's convergence in probability $D_n/\log^2 n\to C_{\rm ht}=1/(2v_*)$ implies $\mathbb P(D_n>h)\ge1/2$ simultaneously as a numerical inequality for **every** $n>e^{bs}$ when $h$ is sufficiently large. Indeed $h/\log^2 n\le b^{-2}<C_{\rm ht}$ and the convergence bound holds for all sufficiently large integers $n$. Half the corresponding size-tail probability gives $\limsup(-\log w_h)/s\le b$. Let $b\downarrow\alpha$.

The same argument gives a transfer result. If an independent integer size $J\ge2$ has $\log\mathbb P(J>x)/\log x\to-\beta$ with $0<\beta\le\theta_*$, then $-\log\mathbb P(D_J>h)/\sqrt h\to\beta\alpha$. Use $p<\beta$ and $p<\theta_*$, choose $B>\alpha$ and $R>\beta\alpha$, and replace the size-tail exponent by $\beta$ in both bounds. Finiteness of $\mathbb E J^p$ follows by integrating the assumed tail. The endpoint $\beta=\theta_*$ follows by taking $p$ up to this common endpoint from below.

## 4. Sizes and heights above a high level

For $\epsilon>0$ the numerator of $\mathbb P(\log K>(\alpha+\epsilon)s\mid D_K>h)$ is at most $\exp[-(\alpha+\epsilon)s+o(s)]$ by the size tail. The denominator is $w_h=\exp[-\alpha s+o(s)]$.

For the other direction take $0<\epsilon<\alpha$ and put $x=e^{(\alpha-\epsilon)s}$. From $f_k=O(\log(2k)/k^2)$ and $\theta=\theta_*>1$,

$$
\mathbb E[K^\theta\mathbf1_{\{K\le x\}}]
\le C_\theta (1+\log x)x^{\theta-1}.
$$

Multiply (1) by $f_n$ and sum up to $x$. The contribution of the product term is bounded by $e^{\theta v-\theta a_\eta s}\mathbb E[K^\theta\mathbf1_{\{K\le x\}}]$. Its exponential rate of decay in $s$ is at least $\theta a_\eta-(\theta-1)(\alpha-\epsilon)$. Choose $\eta$ sufficiently small that this exceeds $\alpha$. The remaining errors also decay faster than $w_h$ by $R>\alpha$. This proves the claimed conditional concentration of $\log K/s$. Finally, for every $\delta>0$ the conditional probability of $D_K>(1+\delta)h$ is $w_{\lfloor(1+\delta)h\rfloor}/w_h=\exp[-\alpha(\sqrt{1+\delta}-1)s+o(s)]$, proving the relative-height assertion.

## Reproduction and scope

Run the following command in this directory.

~~~sh
python check_tail.py | cmp - tail-checks.json
~~~

The standard-library program brackets the unique root of $\theta\psi'(\theta)=\kappa(\theta)$ with exact rational bounds and checks the stated enclosure for $\alpha=\sqrt{2\psi'(\theta_*)}$. It also verifies the fragment moment generator for each integer mark count $2\le r\le m\le36$, using the finite split rates. These finite checks accompany the written probability proof. The analytic limit has not been formalized in Lean. The result gives a logarithmic equivalent for a limiting profile. A multiplicative equivalent for $w_h$ and a second-order correction remain open. A subsequent variance estimate gives the uniform finite-tree profile up to each fixed subcritical fraction of tree height. [Growing-level theorem](./moving-width.md)

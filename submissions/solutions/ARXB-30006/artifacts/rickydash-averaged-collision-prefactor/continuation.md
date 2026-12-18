# The unique dominant singularity of the tree-shape collision series

For two independent critical beta-splitting trees, let $S_2(n)$ be the probability that their shapes agree at $n$ leaves. The ordinary generating function $\sum_{n\ge1} S_2(n)w^n$ has **exactly one singular point on its circle of convergence**, at the positive real point $w=1/\rho_2$. This holds for both ordered and unordered children. The proof works for every fixed real shape moment $1\le s<\infty$. A separate consequence is that even the most probable shape accounts for an exponentially vanishing fraction of the total $s$th moment as the number of leaves grows. [Aldous and Janson, §4.6](https://arxiv.org/html/2303.02529v3#S4.SS6) · [Prior collision recursion](https://github.com/Okidoki9903/unsolved-science/pull/2311) · [Earlier uniform Fourier estimate](./fourier.md)

## Notation and the strict gap at the maximum shape

Write $S_s(n)=\sum_T p_n(T)^s$, $\rho_s=\lim_n S_s(n)^{1/n}$, $c_s=1$ for unordered children and $c_s=2^{s-1}$ for ordered children. Set $a_n=S_s(n)/(c_s n^s\rho_s^n)$, $A(z)=\sum_{n\ge1}a_n z^n$ and $G(z)=A(z)/z$, with $G(0)=a_1$. We use three facts established on this branch. The positive partial sums satisfy $\sum_{n\le N}a_n\sim(\log N)^s$. In particular,

$$\max_{1\le n\le N}a_n=o((\log N)^s). \tag{1}$$

Indeed the jumps of the rescaled increasing functions $x\mapsto (\log N)^{-s}\sum_{n\le N^x}a_n$ tend uniformly to zero on $[0,1]$, since these functions converge uniformly to the continuous function $x^s$. The second input is the uniform estimate $A(r\zeta)=o((\log(e/(1-r)))^s)$ on any compact set of unit phases $\zeta\ne1$ as $r\uparrow1$. The third is the normalized root recursion

$$2 H_{n-1}^s a_n=\sum_{i+j=n}a_i a_j-e_n,\qquad n\ge2. \tag{2}$$

Here $H_k=\sum_{j=1}^k1/j$ and $i,j\ge1$. Ordered children have $e_n=0$. Unordered children have $e_{2m+1}=0$ and $e_{2m}=(1-2^{1-s}) S_{2s}(m)/(m^{2s}\rho_s^{2m})$. [Positive average and exact recursion](./proof.md) · [Individual jumps and uniform Fourier estimate](./fourier.md)

Let $M_n=\max_T p_n(T)$ and $\mu_*=\limsup_n M_n^{1/n}$. It is positive since there are at most $4^n$ shapes. For a tree with children of sizes $i,j$ there are at most two placements, each having ordered split factor $(i+j)/(2H_{i+j-1}ij)$. Thus for either convention, any trial $r>0$ and $b_n(r)=M_n/(n r^n)$,

$$H_{n-1}b_n(r)\le\max_{i+j=n} b_i(r)b_j(r). \tag{3}$$

For each $N\ge1$ we claim $\max_{i\le N}b_i(\mu_*)\ge H_N$. Otherwise continuity of this finite maximum gives some $0<r<\mu_*$ with $B=\max_{i\le N}b_i(r)<H_N$. For $n>N$, strong induction using (3) gives $H_{n-1}b_n(r)\le B^2\le H_{n-1}B$. Thus $b_n(r)\le B$ for all $n$, which would imply $\limsup M_n^{1/n}\le r$. This proves the claim. The finite-threshold induction also underlies the previous numerical upper certificate for unordered shapes. [Maximum-shape root law and upper certificate](https://github.com/RickyDash/unsolved-science/blob/edbce270638270c83abc921a633d77ca8c87e9a2/submissions/solutions/ARXB-30006/artifacts/rickydash-most-likely-unordered/proof.md)

Trivially $\rho_s\ge\mu_*^s$ since $S_s(n)\ge M_n^s$. Equality would imply $a_n\ge b_n(\mu_*)^s/c_s$ for every $n$. The claim would give $\max_{n\le N}a_n\ge H_N^s/c_s$ for every $N$, contradicting (1). This proves

$$\boxed{\mu_*^s<\rho_s,\qquad \rho_{s+t}\le\mu_*^t\rho_s<\rho_s^{1+t/s}\quad(t>0).} \tag{4}$$

The middle inequality follows by summing $p_n(T)^{s+t}\le M_n^t p_n(T)^s$ and taking exponential rates. In particular $\limsup_n (M_n^s/S_s(n))^{1/n}=\mu_*^s/\rho_s<1$. For fixed finite $s$, the distribution with mass $p_n(T)^s/S_s(n)$ on shapes therefore has an exponentially small largest atom. No numerical bound on $\mu_*$ is needed for the strict inequality.

## A radial integral equation

There is a probability measure $\nu_s$ on $[0,1]$ with moments

$$\int_0^1 x^k\,d\nu_s(x)=H_{k+1}^{-s},\qquad k=0,1,\ldots. \tag{5}$$

The reciprocal harmonic sequence at $s=1$ is classical. We give the construction needed for all real $s>0$. Put $d\lambda(x)=x\,dx/(1-x)$ for $0<x<1$. Then $H_{k+1}=1+\int(1-x^k)\,d\lambda(x)$ by expanding the finite geometric sum. Truncate $\lambda$ to $x\le1-h$ and call the resulting finite measure $\lambda_h$. Given a gamma random variable $Y$ with shape $s$ and rate 1, take a Poisson collection of multiplicative factors of intensity $Y\lambda_h$. Its product $X_h$ lies in $[0,1]$, with the empty product equal to 1. Conditional on $Y$, the $k$th moment is $\exp(-Y\int(1-x^k)\,d\lambda_h)$. Integrating in $Y$ gives $(1+\int(1-x^k)\,d\lambda_h)^{-s}$. As $h\downarrow0$, weak compactness gives a limit with moments (5), and polynomial approximation makes that measure unique. The measure result is an input to the tree argument. [Berg and Durán, harmonic moment sequences](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/some-transformations-of-hausdorff-moment-sequences-and-harmonic-numbers/CD2BF5C58066B1EA358CA774B7EDB86D)

Write $\ell(x)=\log(e/(1-x))$. The measure has no atom at 1 by (5) and dominated convergence as $k\to\infty$. For $0<h\le1/2$ and $k=\lfloor1/h\rfloor$, the moment in (5) is at least $(1-h)^k\nu_s([1-h,1])$. The first factor is bounded below by a positive absolute constant, and $H_{k+1}\ge c\,\ell(1-h)$. Consequently

$$ m_h:=\nu_s((1-h,1])\le C_s\,\ell(1-h)^{-s}. \tag{6}$$

Define
$$B_0(z)=a_1-\tfrac12\sum_{n\ge2}e_n H_{n-1}^{-s}z^{n-1}.$$
This is constant for ordered children. In the unordered case its radius is at least $\rho_s/\sqrt{\rho_{2s}}>1$ by (2) and (4). For $s=1$ the diagonal vanishes in either convention. For two unordered trees the existing certified bounds $\mu_*\le0.48610$ and $\rho_2\ge0.43175$ imply a radius at least $\sqrt{\rho_2}/\mu_*>1.35$. The upper bound on the largest tilted atom's exponential rate in that case is $0.48610^2/0.43175<0.548$. [Collision-rate certificate](https://github.com/Okidoki9903/unsolved-science/pull/3942) · [Maximum-shape certificate](https://github.com/Okidoki9903/unsolved-science/pull/3944)

Equation (2) and (5) now give, throughout $|z|<1$,

$$G(z)=B_0(z)+\frac z2\int_0^1 G(xz)^2\,d\nu_s(x). \tag{7}$$

In fact the quadratic term at degree $n-1$ is $\tfrac12 H_{n-1}^{-s}\sum_{i+j=n}a_i a_j$, because the squared series has $x$-exponent $n-2$. Absolute convergence on compact subdisks justifies integrating the coefficients.

## Boundedness up to arcs away from 1

Fix a nonempty compact set $K$ of unit phases disjoint from 1. Put $M(u)=\max_{\zeta\in K,\,0\le r\le u}|G(r\zeta)|$ for $0\le u<1$. The uniform Fourier estimate and boundedness on interior compact sets imply $M(u)=o(\ell(u)^s)$. The function $M$ is nondecreasing and continuous for $u<1$ by uniform continuity on each compact family of rays.

Write $L=\ell(1-h)$ and $J_h=\int_{[0,1-h]}M(x)^2\,d\nu_s(x)$. Equation (6), with a larger constant for bounded levels, gives $\nu_s(\ell(x)>v)\le C_s v^{-s}$ for $v\ge1$. Integration of $2s v^{2s-1}\nu_s(\ell(x)>v)$ up to $L$ yields $\int_{\ell\le L}\ell(x)^{2s}\,d\nu_s(x)=O_s(L^s)$. Given $\varepsilon>0$, $M(x)^2\le\varepsilon\ell(x)^{2s}$ above a fixed $x_0<1$, while $M$ is bounded below this cutoff. Hence $J_h=o(L^s)$.

Set $b_h=\sup_{|z|\le1}|B_0(z)|+J_h/2$. Splitting (7) at $1-h$, using $xr\le x$ for the first part and $xr\le r$ for the tail gives

$$M(R)\le b_h+\tfrac12m_h M(R)^2\quad(0\le R<1). \tag{8}$$

By (6), $m_h b_h=o(1)$. Choose a fixed $h$ so small that $2 m_h b_h<1$. Since $M(0)=a_1\le b_h$ and $b_h>0$, a first crossing of $2b_h$ in (8) would give $2b_h\le b_h+2m_h b_h^2<2b_h$. Continuity excludes the crossing, proving $\sup_{\zeta\in K,\,0\le r<1}|G(r\zeta)|<\infty$.

## Extension across the circle

Fix any $\zeta_0\ne1$ on the unit circle. Choose an open angular interval $I$ about its argument whose closure avoids 1 on the unit circle. For $0<\eta\le\eta_0$ let
$$D_\eta=\{|z|<1/2\}\ \cup\ \{0<|z|<1+\eta,\ \arg z\in I\}.$$
These domains are star-shaped about zero. Fix $\eta_0>0$ inside the surplus radius of $B_0$, so $|B_0|\le C$ on $|z|\le1+\eta_0$. By the preceding section there is an $M<\infty$ bounding the disk solution $G$ on $D_{\eta_0}\cap\{|z|<1\}$.

Choose $B>2(C+(1+\eta_0)M^2/2+M+1)$, then $h>0$ with $(1+\eta_0)m_h B<1/2$. Finally take $\eta>0$ so small that $\eta\le\eta_0$ and $(1-h)(1+\eta)<1$. For $z\in D_\eta$ the function
$$B_h(z)=B_0(z)+\frac z2\int_{[0,1-h]}G(xz)^2\,d\nu_s(x)$$
uses only values in the original disk. It is holomorphic and bounded by $C+(1+\eta_0)M^2/2$. On the closed ball of radius $B$ in the Banach space of bounded holomorphic functions on $D_\eta$, consider
$$\Phi(f)(z)=B_h(z)+\frac z2\int_{(1-h,1]}f(xz)^2\,d\nu_s(x).$$
Star-shapedness ensures all needed arguments lie in $D_\eta$. All these integrals are holomorphic by dominated integration on compact sets, or by Morera's theorem. The map preserves the ball since its tail is at most $(1+\eta_0)m_h B^2/2<B/4$. Factoring the difference of squares gives Lipschitz constant at most $(1+\eta_0)m_h B<1/2$. There is a unique fixed point in the ball. Its restriction to the disk intersection agrees with $G$, since both are bounded by $B$ there and the same difference estimate gives uniqueness on that star-shaped intersection. Thus $A(z)=zG(z)$ extends holomorphically across $\zeta_0$. At $z=1$ its radial values grow as $(\log(1/(1-r)))^s$ by the positive-average theorem. This proves uniqueness of the dominant singularity for $A$.

The same assertion transfers to the ordinary generating function of the probabilities. Let $k=\lceil s\rceil$ and $d=k-s$. For $d>0$, let $X=\exp(-Y)$ with $Y$ gamma of shape $d$ and rate 1. For $d=0$ put $X=1$. Then $\mathbb E X^{n-1}=n^{-d}$. The function $z\,\mathbb E G(Xz)$ is holomorphic on the same local domain and has coefficients $a_n n^{-d}$ in the disk. Applying $(z\,d/dz)^k$ gives the coefficients $n^s a_n$. After multiplying by $c_s$ and substituting $z=\rho_s w$ this is $\sum S_s(n)w^n$. At the positive real boundary the series diverges radially because the coefficients $n^s a_n$ dominate $a_n$. All the other boundary points admit the continuation just proved.

This locates the singularities on the circle. It leaves open the expansion in a complex neighborhood approaching the positive singularity and an asymptotic equivalent for $S_2(n)$ at an individual leaf count. The bound on each closed arc may depend on its distance from 1. The limiting and continuation arguments are written proofs for mathematical review.

## Reproduce the checks

Run these commands from this directory. The standard-library checker uses exact rational arithmetic. It tests the radial equation and the maximum-shape bound against directly enumerated trees, the harmonic moment inequalities and truncated moment construction, and the finite bound on the identical-child correction. The Lean file checks finite ordered-ring implications used in the maximum principle, the first-crossing argument and the contraction estimate. The analytic fixed point and the strict asymptotic gap have written proofs. [Checker](./continuation_check.py) · [Expected output](./continuation-checks.json) · [Lean declarations](./Prefix.lean) · [Lean replay command](./proof.md)

Enumeration of all 6,918 plane shapes through ten leaves gave 216 transformed-coefficient identities, including 45 nonzero identical-child corrections. All 3,200 exact signed differences of the harmonic moments had the required sign. The finite shape weights obeyed 240 moment comparisons, 168 strictly. The Lean 4.36.0 compiler, independent kernel replay and axiom audit passed on 41 declarations in the combined file.

~~~sh
python continuation_check.py > continuation-replay.json
cmp continuation-checks.json continuation-replay.json
~~~

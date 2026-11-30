# Stability of the original fixed-point equation for positive second weight

In Section 4 of [Nithiarayaphaks and Sintunavarat, *New results and open questions on the theory of convex orbital Lipschitz mappings*, Filomat 38:13 (2024), pp. 4759–4765](https://www.pmf.ni.ac.rs/filomat-content/2024/38-13/38-13-23-20716.pdf#page=6), the authors ask for conditions giving Ulam–Hyers stability and well-posedness of $x=Tx$ in Definitions 2.1 and 3.1 when $\gamma>0$. Here Ulam–Hyers stability means that every $x$ has an exact fixed point $p$ with $\|x-p\|\le K\|x-Tx\|$ for a uniform constant $K$. Well-posedness means a unique fixed point to which every sequence of vanishing residuals converges. Both conclusions below concern $T$ itself.

## Quadratic weak orbital maps in Hilbert space

For Definition 2.1, take any witness $\beta>0$ and $0<\gamma\le (1+\beta^2)^{-1}$ for (7). Then (7) is required for every $x$ and every $\lambda>0$ with $\lambda+\gamma\le1$. A sufficient condition is strong decreasingness exactly as in Definition 2.3. Under that condition, there is a unique $p=Tp$ and

$$\|x-p\|\le \|x-Tx\|\qquad(x\in C).$$

In fact, let $C$ be any nonempty subset of a real or complex inner-product space. With $x,y\in C$ fixed, pass to zero through the independent weight $t\in(0,1]$ in (8):

$$t\operatorname{Re}\langle x-y,Tx-Ty\rangle +(1-t)\|x-y\|\,\|T^2x-T^2y\|\le 0.$$

The nonnegative product in the second term must vanish. Thus $T^2$ is constant, say $T^2x=p$. Since $T$ and $T^2$ commute, $Tp=p$, and every fixed point equals $p$. At $t=1$ and $y=p$, (8) gives $\operatorname{Re}\langle x-p,Tx-p\rangle\le0$. Expanding the square of $(x-p)-(Tx-p)$ gives

$$\|x-Tx\|^2\ge \|x-p\|^2+\|Tx-p\|^2\ge \|x-p\|^2.$$

This implies convergence of every sequence with residual tending to zero. This use of (8) is independent of the quadratic estimate and graph closedness. It applies, in particular, under the positive-$\gamma$ assumptions of Theorem 2.4. A constant map on a set containing a point different from $p$ meets (7) for every admissible parameter choice and attains equality, so the constant one is sharp.

## Weak convex orbital maps in Banach space

Let $C$ be a nonempty closed convex subset of a real or complex Banach space and let $T:C\to C$ have closed graph. Use a witness $0<\beta<1$ and $0<\gamma<1$ as in (16). For a chosen admissible $\lambda>0$, $\lambda+\gamma\le1$, write

$$S=(1-\lambda-\gamma)I+\lambda T+\gamma T^2.$$

Suppose that this weight pair satisfies the source's condition (W1) with $0\le k<1$, namely $\|Sx-Tx\|\le k\|x-Tx\|$ for every $x\in C$. The range $\gamma<1$ follows automatically once an admissible positive $\lambda$ is chosen. Definition 3.1 allows $\gamma=1$, for which there is no such $\lambda$.

For every $x\in C$, $P(x)=\lim_{n\to\infty}S^nx$ exists, $TP(x)=P(x)$, and

$$\|x-P(x)\|\le \frac{1+k}{(\lambda+\gamma)(1-\beta)}\|x-Tx\|.\tag{1}$$

In particular, the equation is Ulam–Hyers stable. Within this class it is well-posed exactly when it has a unique fixed point. For example, uniqueness follows if $T$ strictly decreases the distance between every pair of distinct points. The identity map satisfies (16) and (W1) on any nontrivial $C$, showing that the unrestricted class need not have uniqueness.

For the proof, the graph of $S$ is unnecessary. The source's triangle-inequality step (19) gives $\|Sx-S^2x\|\le q\|x-Sx\|$ with $q=1-(\lambda+\gamma)(1-\beta)\in[0,1)$. Put $x_n=S^nx$ and $R=\|x-Sx\|$. Then $\|x_{n+1}-x_n\|\le q^nR$. Each weighted term in (16) is nonnegative, giving separately

$$\begin{aligned}
\|Tx_{n+1}-Tx_n\|&\le\frac{(\lambda+\gamma)\beta}{\lambda}q^nR,\\
\|T^2x_{n+1}-T^2x_n\|&\le\frac{(\lambda+\gamma)\beta}{\gamma}q^nR.
\end{aligned}$$

All three sequences are Cauchy in $C$. By the closed graph of $T$, the constituent limits are $p$, $Tp$, and $T^2p$. Taking limits in the affine recursion gives $p=Sp$. Condition (W1) gives $p=Tp$, as in the source's Lemma 1.4. Summing the geometric bound yields $\|x-p\|\le R/(1-q)$, and (W1) gives $R\le (1+k)\|x-Tx\|$. This proves (1). If $p$ is unique, every $P(x)$ equals $p$, so (1) sends all vanishing-residual sequences to $p$.

The bound is attained for $C=\mathbb R$ and $Tx=t x$ with $0<t<1$, at $\lambda=1-\gamma$. Take $\beta=(1-\gamma)t+\gamma t^2$ and $k=\gamma t$. For each admissible $\lambda'$ the ratio $(\lambda't+\gamma t^2)/(\lambda'+\gamma)$ is at most $\beta$, so (16) holds at every admissible weight, as required by Definition 3.1. At $\lambda=1-\gamma$, the ratio between $\|Sx-Tx\|$ and $\|x-Tx\|$ is $k$ at every nonzero $x$. The factor in (1) is $1/(1-t)$, the exact norm-to-residual ratio.

## Relation to published results

The geometric orbit estimate is the one used by the source in Theorem 1.3. The two constituent-orbit estimates above justify the limiting step directly for (16) using closedness of the graph of $T$. The conversion of the averaged residual via (W1) gives a bound for the original residual, with equality possible even at a nonzero second weight.

Zhou, Li, Saleem, Popescu and Secelean, [*Fixed point results for generalized convex orbital Lipschitz operators*, Demonstratio Mathematica 57, 20240082 (2024)](https://doi.org/10.1515/dema-2024-0082), Theorems 2.7–2.9, establish Ulam–Hyers stability of averaged fixed-point equations under separate constituent bounds. The single weighted condition (16) can hold even when a constituent has orbital ratio greater than one. For example, on $\mathbb R^3$ with the supremum norm take $T(x,y,z)=(3y/2,0,z)$, $\gamma=1/2$ and $\beta=3/4$. Then $\|Tu-TSu\|=(3/2)(\lambda+\gamma)|y|$ for $u=(x,y,z)$, $T^2u=T^2Su$, and $\|u-Su\|\ge(\lambda+\gamma)|y|$. These give (16) for every admissible weight, and the first constituent ratio attains $3/2$ by choosing $x=3\lambda y/[2(\lambda+\gamma)]$ with $y\ne0$. At $\lambda=1/2$, (W1) holds with $k=3/4$. The global Lipschitz constant of $T^2$ is one, since it projects onto the $z$ axis. Consequently the weighted sum of separate upper bounds for $T$'s orbital ratio and the global Lipschitz constant of $T^2$ exceeds $\lambda+\gamma$, so those bounds cannot yield a graphical contraction here.

`OrbitalStability.lean` checks the full weighted norm estimate, the limit identified by the closed graph, the (W1) residual estimate, and the strong-decreasing bound in both real and complex inner-product spaces. It encodes a nonempty closed convex Banach domain through a complete subtype and the stated affine formula for its self-map. Lean also proves the well-posedness equivalence in `wellposed_iff_unique`. Its scalar sharpness results validate both source class examples: the constant map has the positive-weight quadratic and strong-decreasing bounds and attains equality, and the parametric map $Tx=tx$ satisfies the weighted inequality for every admissible first weight and attains the claimed original-equation bound at $\lambda=1-\gamma$.

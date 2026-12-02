# Compactness and the interpolative fixed-point conclusions

Debnath asks in §5(9) whether compactness of the values can be dropped. The closed bounded hypotheses suffice for the single-map conclusions in Theorems 2.2 and 2.5. The stated Theorems 2.7 and 3.1 and Corollary 3.2 have counterexamples even with compact singleton values. Their inequalities also have counterexamples with closed bounded noncompact values. [Source, pp. 468–474](https://doi.org/10.24193/fpt-ro.2025.2.08).

## The single-map conclusions that extend

Write $d_T(x)=\operatorname{dist}(x,T(x))$ and let $H$ denote Hausdorff distance. Suppose $T$ has nonempty closed bounded values on a complete metric space, and for all $x,y$ outside its fixed-point set,
\[
H(Tx,Ty)\le \rho\,d(x,y)^b\,d_T(x)^a\,d_T(y)^c,\qquad
0\le \rho<1,\quad a,c>0,\quad b\ge0,\quad a+b+c=1 .
\]
When $b=0$ the distance factor is omitted. Weighted AM–GM bounds the right side by $\rho[b\,d(x,y)+a\,d_T(x)+c\,d_T(y)]$. The following proof also covers this additive bound directly.

Assume no point is fixed, so each $d_T(x)>0$ by closedness. Choose $\eta>0$ small enough that $\rho(1+b\eta)<1$. From $x_n$, choose $x_{n+1}\in T(x_n)$ with $d(x_n,x_{n+1})\le(1+\eta)d_T(x_n)$. Approximation of an infimum gives the choice. The Hausdorff bound and membership of $x_{n+1}$ give
\[
d_T(x_{n+1})\le H(Tx_n,Tx_{n+1})
   \le \rho[(b(1+\eta)+a)d_T(x_n)+c d_T(x_{n+1})].
\]
Thus $d_T(x_{n+1})\le q\,d_T(x_n)$ with $q=\rho(b(1+\eta)+a)/(1-\rho c)<1$. The step lengths are summable and $x_n$ converges to a point $x_*$. The triangle inequality, $x_{n+1}\in T(x_n)$ and the same bound give
\[
d_T(x_*)\le d(x_*,x_{n+1})+\rho[b\,d(x_n,x_*)+a\,d_T(x_n)+c\,d_T(x_*)].
\]
Letting $n\to\infty$ gives $d_T(x_*)\le\rho c\,d_T(x_*)$, hence $d_T(x_*)=0$. Closedness now yields a fixed point.

For the enriched map $\Phi$ on a Banach space, take $\lambda=(1+k)^{-1}$ and $T(x)=(1-\lambda)x+\lambda\Phi(x)$. The affine images remain closed and bounded. The fixed-point sets agree and $d_T(x)=\lambda d_\Phi(x)$. Theorem 2.2 is the case $b=0$ with interpolation weights $\alpha,1-\alpha$. For Theorem 2.5, the exponent of $d(x,y)$ is $b=B$, and the coefficient after averaging is $\rho=\sigma\lambda^B$. This proves the two closed bounded extensions via the classical multivalued Reich estimate. Restricting the estimate to nonfixed points suffices for existence because the inequality becomes global under the assumption that no fixed point exists. The approximate selection step is Nadler's argument. Debnath also points to his earlier closed bounded contractive inequalities in §5(9). [Multivalued Reich theory, Definition 1.1 and Theorem 3.2](https://doi.org/10.1155/2010/178421), [Nadler 1969](https://doi.org/10.2140/pjm.1969.30.475), [Debnath 2022](https://doi.org/10.1002/mma.7875).

Alansari and Ali's 2021 Definition 2.1 and Theorem 2.2 already give both normalized single-map statements for $0<\rho<1$, by setting the metric coefficient and $\gamma$ equal to $1$. The $\rho=0$ case follows from any positive bound. The positive part here gives the specialization to the source's enriched maps and its machine-checked proof. [Alansari and Ali 2021](https://doi.org/10.1186/s13662-021-03462-1).

## The lower total exponent fails

For $\sigma>0$ and $s=A+B<1$, choose $\varepsilon>0$ such that $2\varepsilon\le\sigma\varepsilon^s$. Let $g(x)=\varepsilon$ if $x\le0$, and $g(x)=-\varepsilon$ if $x>0$. On $\mathbb R$, take $T(x)=\{g(x)\}$. Then $d_T(x)\ge\varepsilon$ for every $x$, there are no fixed points, and $H(Tx,Ty)\le 2\varepsilon$. Therefore the exact inequality in Theorem 2.7 holds with $k=0$. Taking the same map in both slots gives Corollary 3.2's inequality and the absence of a common fixed point.

For genuinely noncompact values, use $\mathbb R\times\ell^2$ with its maximum norm and set $T(x,h)=\{g(x)\}\times B$, where $B$ is the closed unit ball of $\ell^2$. Every value is closed and bounded. The standard orthonormal sequence proves noncompactness. The distance is still at least $\varepsilon$. The Hausdorff distance between $\{u\}\times B$ and $\{v\}\times B$ is precisely $|u-v|$. The lower bound uses the first coordinate, and the upper bound pairs each point with the same second coordinate.

The earlier Konwar–Srivastava–Debnath–Srivastava Corollary 1, cited in the proof of Theorem 2.7, prints the same lower-total-exponent estimate. Its proof compares $t^B$ to $t^{1-A}$ in the wrong direction when $0<t<1$. The singleton example also applies to that corollary. [Axioms 11 (2022), 76, Definition 3 and Corollary 1](https://doi.org/10.3390/axioms11020076).

## The cross inequality alone does not give a common fixed point

Choose $a\in(0,1)$ and $\sigma\in(0,1)$. Let $\varepsilon\in(0,1/4)$ satisfy $\varepsilon^a\le\sigma(1/2)^a$. On $\mathbb R$, take
\[
\Phi(x)=\begin{cases}\{x\},& |x|\ge 1/2,\\\{1\},& |x|<1/2,\end{cases}
\qquad
\Psi(y)=\begin{cases}
\{y\},&|y|\le 1/4,\\
\{1+\varepsilon\},&|y|> 1/4,\ y\le1,\\
\{1-\varepsilon\},&|y|>1/4,\ y>1.
\end{cases}
\]
Their fixed-point sets are the disjoint nonempty closed sets $\{|x|\ge1/2\}$ and $\{|x|\le1/4\}$. Both nonfixed domains are nonempty. For any pair where Theorem 3.1 requires a comparison, $d_\Phi(x)\ge1/2$, $d_\Psi(y)\ge\varepsilon$ and $H(\Phi x,\Psi y)=\varepsilon$. Its exact inequality with $k=0$ follows from $\varepsilon\le\sigma(1/2)^a\varepsilon^{1-a}$.

The statement of Theorem 3.1 imposes the cross inequality on a pair of multivalued mappings. Its proof describes the two maps as MEIK contractions, then invokes Konwar et al.'s Theorem 2, which also imposes the same cross condition. The example satisfies the printed hypotheses. For example, $\Psi$ fails the separate homogeneous single-map interpolation inequality, as is seen by comparing $1$ with $y\downarrow1$ from above. [Debnath, Theorem 3.1](https://doi.org/10.24193/fpt-ro.2025.2.08), [Konwar et al., Theorem 2](https://doi.org/10.3390/axioms11020076).

The same construction works on $\mathbb R\times\ell^2$. In each region where the one-dimensional map is the identity, keep the singleton of the input. Replace outputs at the other points by the indicated first coordinate times the closed unit ball of $\ell^2$. The same first-coordinate tests give the same two fixed-point sets times $\ell^2$. All required comparisons involve two vertical noncompact sets and have the same Hausdorff distance.

For either family of counterexamples one can also prescribe $k>0$. For a normalized map $T$, define $\Phi(x)=(1+k)T(x)-kx$. This preserves fixed points and scales the two sides of the enriched inequality by $1+k$ and $(1+k)^s$, respectively, where $s$ is the total exponent. The homogeneous pair is therefore unchanged. In the lower-total-exponent example, choose $\varepsilon$ with $2\varepsilon\le\sigma(1+k)^{s-1}\varepsilon^s$.

## The pair theorem with separate single-map estimates

If both maps also satisfy homogeneous interpolative Kannan inequalities individually, the common fixed-point conclusion holds with nonempty closed bounded values. Work after averaging by the common enrichment parameter. For every pair of active evaluations $T_i(x),T_j(y)$, meaning $x\notin T_i(x)$ and $y\notin T_j(y)$, one can apply a single-map or cross estimate. Since $u^a v^{1-a}\le\max(u,v)$ for $u,v\ge0$ and $0<a<1$, these bounds give
\[
H(T_i(x),T_j(y))\le\rho\max(d_{T_i}(x),d_{T_j}(y))
\]
with a common $\rho<1$. If there is no common fixed point, at each $x_n$ pick an active $T_{i_n}$ and choose $x_{n+1}\in T_{i_n}(x_n)$ within $(1+\eta)d_{T_{i_n}}(x_n)$ of $x_n$. Put $r_n=d_{T_{i_n}}(x_n)$. Then $0<r_{n+1}\le\rho\max(r_n,r_{n+1})$, giving $r_{n+1}\le\rho r_n$. The steps are summable, so $x_n\to x_*$. For any map $T_j$ still active at $x_*$, put $r_*=d_{T_j}(x_*)>0$. Membership of $x_{n+1}$ and the last bound imply $r_*\le d(x_*,x_{n+1})+\rho\max(r_n,r_*)$. The limit gives $r_*\le\rho r_*$, a contradiction. Thus both maps fix $x_*$.

## Relation to earlier corrections

Ansari, Nazari and Jafari Petroudi identify gaps in the exact earlier Corollary 1 and in Debnath's Theorem 2.7 and Corollary 3.2. They also point out the role of exponent normalization and weighted AM–GM. Gaba, Aydi and Mlaiki already give a two-point metric counterexample to the analogous lower-total-exponent single-valued claim. The examples above realize the failure on an entire Banach space and with genuinely noncompact images. The homogeneous cross-comparison counterexample concerns the separate Theorem 3.1, and its obstruction persists with disjoint nonempty closed fixed-point sets. [Ansari, Nazari and Jafari Petroudi, Remarks 4.7–4.9 and §5](https://doi.org/10.1155/jofs/1157040), [Gaba, Aydi and Mlaiki, Example 1](https://doi.org/10.3390/axioms10030212).

`Compactness.lean` verifies the two singleton counterexamples using Mathlib's Hausdorff and point-to-set distances. It also proves the closed bounded fixed-point theorem for normalized single maps. The affine transport, the noncompact max-norm lifts, and the additional pair theorem with separate single-map estimates are proved above.

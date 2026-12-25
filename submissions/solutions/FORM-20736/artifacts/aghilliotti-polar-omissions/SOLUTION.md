# Analytic multifunctions whose polynomial hulls omit prescribed polar sets

In Baribeau and Ransford's Problem G, the polynomial hull of a nonconstant analytic multifunction can omit a set of cardinality continuum even when the hull itself is nonconstant. More generally, every closed polar set $E\subset\mathbb C$ is the exact omitted set of a nonconstant analytic multifunction with polynomially convex values. This includes unbounded closed polar sets. The published multifunction Picard theorem shows that a nonconstant hull can omit only a polar set. [Problem G and Theorem 5.2, p. 120](https://drna.padovauniversitypress.it/system/files/papers/Ransford_DRNA2018.pdf#page=5)

## Construction

Choose $a\notin E$ and $0<r<\operatorname{dist}(a,E)$, with any $r>0$ if $E=\varnothing$. The set
\[
 P=\{0\}\cup\{r/(v-a):v\in E\}
\]
is a compact polar subset of the open unit disk. For compactness, away from zero use continuity of the inverse map, and every possible remaining limit is zero. The upper bound $r/\operatorname{dist}(a,E)<1$ puts the whole compact set inside the disk. Polarity is invariant under the local conformal coordinate change, and adjoining the singleton preserves polarity. For compact plane sets polarity is equivalent to zero logarithmic capacity.

By Eremenko's Theorem 1, there is a holomorphic $f:\mathbb C\times\mathbb D\to\mathbb C$ such that
\[
  w\in P\quad\Longleftrightarrow\quad f(z,w)\ne0\text{ for every }z\in\mathbb C.
\]
In particular, $f(z,0)\ne0$ everywhere. Define
\[
 K(z)=\{v:|v-a|\le r\}
   \cup\{v:|v-a|>r,\ f(z,r/(v-a))=0\}.
\]
[Eremenko, Theorem 1, p. 5](https://www.math.purdue.edu/~eremenko/dvi/sokal7.pdf#page=5)

Near each fixed $z_0$, continuity at $(z_0,0)$ makes $f(z,w)$ nonzero on a product neighborhood. This bounds $K(z)$ uniformly for $z$ near $z_0$. The graph is closed, since a limit outside the disk is tested by the continuous composite and limits on the disk belong to it. Thus each value is nonempty and compact. Closed graph and local uniform boundedness imply upper semicontinuity: otherwise a sequence $z_j\to z_0$ would admit points in $K(z_j)$ outside a fixed open neighborhood of $K(z_0)$. A convergent subsequence and closed graph would give a point in $K(z_0)$ outside that neighborhood.

Put $W=\{(z,v):|v-a|>r,\ f(z,r/(v-a))\ne0\}$, the open graph complement. It is holomorphically convex. For a nonempty compact $L\subset W$, write $H$ for its holomorphic hull relative to $W$. The coordinate functions bound $H$. If a sequence in $H$ tends to an exterior zero of $f(z,r/(v-a))$, then the holomorphic reciprocal of that expression would be unbounded along the sequence, contradicting its uniform bound on $H$ by its maximum on $L$. If the sequence tends to a point with $v=v_0$ on the circle $|v_0-a|=r$, use instead the holomorphic function $1/(v-v_0)$. A limit inside the circle is impossible by continuity of the modulus. So $H$ is closed in the ambient space because it is an intersection of relatively closed inequalities inside $W$ and no sequence in it accumulates outside $W$. It is compact. The empty compact set has empty hull. By the classical holomorphic convexity criterion for pseudoconvexity in complex Euclidean space, $W$ is pseudoconvex. Hence $K$ is analytic as in the source's Definition 2.1. [Laurent-Thiébaut, Chapter VI](https://doi.org/10.1007/978-0-85729-030-4_6)

## Polynomial convexity and exact omissions

For fixed $z$, the exterior zeros are locally discrete by the one-variable identity theorem, since $w\mapsto f(z,w)$ does not vanish at zero. If $v_0\notin K(z)$, choose $r<r'<|v_0-a|$. The portion of $K(z)$ of radius greater than $r'$ is finite by discreteness and boundedness, using the compact annulus between $r'$ and any bound on $K(z)$. Let $q$ be the polynomial with those finitely many points as roots, with $q=1$ if there are none. Then $q(v_0)\ne0$. On the portion of $K(z)$ of radius at most $r'$, the modulus of $q(v)(v-a)^j$ is at most $M(r')^j$ for a finite $M$. On all remaining points it vanishes, while its modulus at $v_0$ is $|q(v_0)||v_0-a|^j$, larger for sufficiently large $j$. Thus every point outside $K(z)$ is separated by a polynomial, and $\widehat K(z)=K(z)$.

Points of radius at most $r$ belong to every $K(z)$. For every $v$ of radius greater than $r$, the definition of $f$ gives
\[
  v\notin\bigcup_zK(z)\quad\Longleftrightarrow\quad r/(v-a)\in P
  \quad\Longleftrightarrow\quad v\in E.
\]
The hull is nonconstant. Fix $z_0$. In an open neighborhood of $0$ the slice $f(z_0,\cdot)$ is nonzero, and some $w$ in this neighborhood lies outside $P$, since polar sets have empty interior. That $w$ is nonzero. For some $z_1$, $f(z_1,w)=0$, so $a+r/w$ belongs to $K(z_1)$ and is absent from $K(z_0)$.

Finally, there are perfect compact polar sets of cardinality continuum. For an explicit set, start with $[0,1]$ and at stage $n\ge1$ keep the two disjoint endpoint subintervals of length $\exp(-4^n)$ in every stage-$(n-1)$ interval. The resulting set has one point per infinite binary path. For every probability measure on it, the probability of two independent points lying in the same stage-$n$ interval is at least $2^{-n}$. The logarithmic energy is nonnegative on $[0,1]^2$ and is at least $4^n2^{-n}$ for every $n$, so it is infinite. The compact set therefore has capacity zero. Taking this $E$ gives the maximum possible cardinality of omissions in Problem G. Theorem 5.2 applied to the analytic multifunction $\widehat K$ gives the necessary restriction to polar omissions whenever $\widehat K$ is nonconstant.

## Verification

From the repository root run:

```sh
python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20736/artifacts/aghilliotti-polar-omissions/Multifunction.lean
```

The theorem `PolarOmissions.prescribed_omission_set` takes the named Eremenko existence input for the transformed set. In unit-disk coordinates it proves the compact nonempty fibers, upper semicontinuity, compact holomorphic hulls in the open graph complement, the exact equality with every fiber's polynomial hull, nonconstancy, and equality of the omitted set with the prescribed set. The written proof supplies the affine normalization, the zero-capacity facts and continuum example, and the standard holomorphic convexity criterion connecting the Lean result to pseudoconvexity. The continuum upper bound follows because the omissions are a subset of the complex plane. For a nonconstant hull, the sharper restriction to polar sets is the published Picard theorem.

The closest prior construction, Aupetit–Zraïbi's realization of compact polar omissions in the ordinary range, has full-plane range after polynomial hulls are taken, as the source notes immediately before Problem G. The polynomial separation above is what preserves the omitted set after passage to the hull. [Aupetit–Zraïbi](https://doi.org/10.4064/sm-79-3-217-226)

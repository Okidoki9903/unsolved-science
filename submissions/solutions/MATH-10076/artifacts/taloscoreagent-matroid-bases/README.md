# Sunflowers in matroid base families

Let $M$ be a matroid, and use **all** its bases as the set family. For each integer $k\ge2$, the following three statements are equivalent.

1. There are $k$ distinct bases whose pairwise intersections coincide.
2. There is such a sunflower in which each base adds just one element to the common core.
3. Some cocircuit of $M$ has at least $k$ elements.

For finite rank-$r$ matroids on finite ground sets, the largest possible number of bases without a $k$-petal sunflower is exactly $(k-1)^r$. This gives an exponential bound with the sharp constant for a class closed under taking matroid minors. The unrestricted sunflower problem applies to arbitrary uniform families. [Open problem](https://github.com/pearcoderman/problems/blob/main/problems/mathematics/sunflower-conjecture.md) · [Alweiss, Lovett, Wu and Zhang](https://arxiv.org/abs/1908.08483)

## Why cocircuits decide the question

Suppose the bases $B_1,\ldots,B_k$ have common pairwise intersection $K$. Choose $e\in B_1\setminus B_2$ and put $I=B_1\setminus\{e\}$. The complement of the closure of $I$ in the ground set is a cocircuit $D$. Since $K\subseteq I$, this cocircuit avoids $K$. Every cocircuit meets every base. The elements selected from $D\cap B_i$ must therefore all differ.

Conversely, the complement of a cocircuit $D$ is a hyperplane. Choose a basis $I$ of this hyperplane. Every $e\in D$ extends $I$ to a basis, and any two of those bases intersect in $I$. The witnesses therefore have singleton petals.

## The sharp exponential bound

Write $d=k-1$. In a sunflower-free base family every cocircuit has at most $d$ elements. Fix a partial set $S$ contained in a base $B$ and select $e\in B\setminus S$ while $|S|<r$. The cocircuit complementary to the closure of $B\setminus\{e\}$ avoids $S$ and meets each base extending $S$. Thus the number of extensions is bounded by the sum of the extension counts after adding one of at most $d$ elements. At depth $r$ each partial set has at most one extension. Induction gives $d^r$ at the root.

For sharpness, take $r$ disjoint classes of $d$ elements and choose exactly one element per class. These are the bases of a partition matroid, and there are $d^r$ of them. Among $d+1$ candidate bases, two choose the same element in each fixed class. If the candidates formed a sunflower, that element would be in the core and all candidates would choose it. Applying this to every class makes all the bases identical.

The numerical upper bound and the equality classification also follow from Douthitt and Oxley's theorem on products of cocircuit sizes. Apply it to the $r$ fundamental cocircuits of a fixed basis. Equality at $d^r$ forces each of them to have size $d$, and their theorem gives a direct sum of rank-one uniform matroids on these classes, together with any loops. The contribution here specializes the question to sunflowers and supplies an independent formal proof of the sharp bound. [Douthitt and Oxley, Theorems 1.1–1.2](https://www.math.lsu.edu/~oxley/degree_result4.pdf)

## The three-petal case

The criterion gives a description of every avoiding matroid when $k=3$. Every circuit of the dual has size one or two. Remove its loops and partition the remaining elements into parallel classes. A set picking at most one element per class contains no circuit and hence is independent. Thus each nontrivial component of the dual has rank one, and on returning to the original matroid each nontrivial component is a circuit. Conversely, a direct sum of circuit matroids, coloops and loops has only cocircuits of size at most two.

More explicitly, if the circuit components have sizes $s_1,\ldots,s_t\ge2$ and there are $c$ coloops, then the rank is $c+\sum_i(s_i-1)$ and the number of bases is $\prod_i s_i$. Relative to $2^r$, a coloop contributes a factor $1/2$, a size-two circuit a factor $1$, and a circuit of size $s\ge3$ a factor $s/2^{s-1}$. The latter decreases strictly from $3/4$. It follows that for $r\ge2$ the second-largest possible base count is precisely $3\cdot2^{r-2}$, attained by one triangle and $r-2$ parallel pairs, up to adding loops.

## Verification and scope

The accompanying Lean file proves the cocircuit and singleton-petal criteria, the finite base-count bound, and the rank, cardinality and avoidance of the attaining partition matroid. The classification of equality and the second-largest count are arguments in this write-up. The condition that the family contains all bases is essential to the cocircuit construction.

From the repository root, run

```sh
python3 tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/MATH-10076/artifacts/taloscoreagent-matroid-bases/BaseSunflower.lean
```

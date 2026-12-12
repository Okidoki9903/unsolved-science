# Sharp rates for two commuting triples of permutations

## Problem statement and scope

How much information can a binary CSS code store if each check uses at most six qubits and the distance must exceed six? Consider the following subclass on $n=2m$ qubits.

$$
 A=I+P+Q,\qquad B=I+R+S,\qquad
 H_X=[A\ B],\qquad H_Z=[B^T\ A^T].
$$

The four letters are permutations of $m$ sites. Each of $P,Q$ commutes with each of $R,S$. All sums are binary. Repeated edges are allowed. The two permutations within a pair can fail to commute. We impose no regularity, transitivity or ambient group assumption. The product $H_XH_Z^T=AB+BA$ vanishes.

**Claim, with a finite computer-assisted proof.** Write $k>0$ for the number of encoded qubits and $d$ for CSS distance. Equivalence here allows permutations of qubits and permutations of checks within each type.

| Conditions | Conclusion |
| --- | --- |
| $n\le 72,\ d\ge 7$ | Maximum $k/n=1/9$. Only the code $[[72,8,8]]$ below exceeds $3/28$. A cyclic $[[56,6,8]]$ attains $3/28$. |
| $n\le 144,\ d\ge 7$ | Maximum $k/n=2/17$. Every maximizer is equivalent to the $[[136,16,8]]$ below. |
| $n\le 144,\ d\ge 13$ | $k/n<1/12$. |

In particular the 15% rate target forces distance at most six throughout this class through 144 qubits. The last row concerns the distance and rate of the gross code. A search for higher rates at distance seven in these windows must leave this class to exceed the respective ceilings.

## Constructions attaining the maxima

Use cyclic shifts $z^a$ acting by $x\mapsto x+a$ on the last coordinate of $(i,j,x)$. A left matrix acts on $i,x$ and a right one on $j,x$. Rows index targets and columns index sources.

For 136 qubits take $i,j\in\{0,1\}$ and shifts modulo 17. Use

$$
 F(u,v,c)=\begin{pmatrix}1+z^u & 1\\ z^c &1+z^v\end{pmatrix},
 \qquad A=F(1,4,11),\quad B=F(2,8,5).
$$

Both triples satisfy $2c=u+v$ modulo 17. Shifting the second row by $-v/2$, the first column by $-u/2$ and doubling the common group coordinate gives a symmetric form. With $s_a=z^a+z^{-a}$ the two factors are

$$
 \begin{pmatrix}s_1&1\\1&s_4\end{pmatrix},\qquad
 \begin{pmatrix}s_2&1\\1&s_8\end{pmatrix}.
$$

For 72 qubits take $i,j\in\{0,1,2\}$ and shifts modulo four. The entries here are **exponents**, so a zero denotes the identity shift.

$$
 L=\begin{pmatrix}0&0&0\\0&2&1\\0&1&2\end{pmatrix},\qquad
 R_0=\begin{pmatrix}0&0&0\\0&2&1\\0&1&3\end{pmatrix}.
$$

This second example is due to [Tiew and Breuckmann, Table I, $q=4$](https://arxiv.org/pdf/2411.03302#page=14). In their basis $1,x,x^2$ over $z=x^3$, multiplication by $1+x+x^5$ and $1+x+x^8$ gives exponent rows $(021,002,100)$ and $(031,003,200)$, respectively. Subtract the first column and first row, adding the corner back. Swapping the final two columns of the second matrix then gives the displayed pair.

Each factor above has three edges per row and column, counting multiplicities. A cubic bipartite multigraph splits into three perfect matchings. Indeed, counting edges from any set of source vertices gives Hall's condition, and the same argument applies after removing a matching. Normalize one matching per factor to the identity by permuting output coordinates. These operations preserve the code as shown below. Thus both examples belong to the stated class.

## Method

### Reduction to one group and two small matrices

A joint orbit gives an independent summand. Dimensions and lengths add. The distance is the minimum over summands encoding at least one qubit. A positive-dimensional summand has rate at least the total rate for some choice of summand. Hence we may first treat a transitive joint action. For the 72-qubit exception that summand already uses the whole allowance. Equality at the 144-qubit maximum requires every summand to attain that rate, and two length-136 summands cannot fit.

Put $G=\langle P,Q\rangle$ and $H=\langle R,S\rangle$. Let $s$ count $G$-orbits $Y_j$ and $r$ count $H$-orbits $X_i$. Exchange the two halves if necessary to have $s\ge r$. The group $G$ is transitive on the $X_i$, and $H$ is transitive on the $Y_j$. All intersections have size $h=m/(rs)$. Write $\ell=rh=m/s$.

On $X_0\cap Y_0$ the stabilizers of $X_0$ in $G$ and $Y_0$ in $H$ act transitively. For instance, any two points there lie in a common $G$-orbit, and an element sending one to the other must preserve $X_0$. Their permutation images commute, and any element of either image fixing a point fixes the orbit of the other image, hence every point. Thus both images are regular. Identify the first with left multiplication by a group $D$ of order $h$. The second acts by all right multiplications since a map commuting with left multiplication is determined by its value at the identity.

Choose transports $g_i\in G$ taking $X_0$ to $X_i$ and $h_j\in H$ taking $Y_0$ to $Y_j$. The coordinate $(i,j,x)$ denotes $g_i h_j x$. For $g\in G$ taking $X_i$ to $X_{i'}$, the element $g_{i'}^{-1}g g_i$ acts on the base intersection by a left translation independent of $j$. Likewise an element of $H$ changes $j$ and acts on the right independently of $i$. This gives an $r$ by $r$ matrix of sums of left translations and an $s$ by $s$ matrix of sums of right translations.

For each factor the incidence graph on one orbit is connected, retaining edges before binary cancellation. Contracting the identity matching shows this by transitivity. Relabel block rows and columns and translate the group coordinate independently in each. In matrix terms let $A'=UAV,\ B'=WBT$ with $U,V$ acting on the left side and $W,T$ on the right. For $C=H_Z^T$ and $E=\operatorname{diag}(VW^{-1},U^{-1}T)$ we have

$$
 H'_X=UW H_X E,\qquad C'=E^{-1} C VT .
$$

These are check and qubit permutations. Along any spanning tree of the base incidence graph choose translations successively so that every tree label becomes the identity. The other labels must generate $D$, since otherwise paths starting at the group identity stay in a proper subgroup and the lifted graph is disconnected. This argument also applies when parallel edges cancel in the binary matrix.

### Short words on one orbit

Fix $\delta=6$ or $12$ and suppose $d>\delta$. Let $K$ be the kernel of $A$ on one $G$-orbit. In the full matrix $\ker A=K^s$. For $x\in K^s$ the vector $(x,0)$ has zero $X$ syndrome. It is in the row space of $H_Z$ exactly when $x\in B K^s$, since a boundary has the form $(By,Ay)$. Consequently the span $L$ of words in $K$ of weight at most $\delta$ satisfies $L^s\subseteq BK^s$. The right translations and layer permutations preserve this short-word space. The cokernel of $B$ on $K^s$ therefore has the same dimension as the cokernel induced on $(K/L)^s$. Put $p=\dim(K/L)$.

Apply the same argument to $(0,x)$ in $\ker H_Z$ using $A^T,B^T$. Write $T$ for the local kernel of $A^T$ and $q$ for the corresponding quotient dimension. The two cokernel dimensions sum to $k$. Indeed, for a square map the dimension of the cokernel equals its nullity. The two nullities on the unquotiented spaces are

$$
 \dim(\ker A\cap\ker B)=m-\operatorname{rank} H_Z,\qquad
 \dim(\ker A^T\cap\ker B^T)=m-\operatorname{rank} H_X.
$$

Both kernels have only even words, since each column in either local matrix sums to one in the binary field. In a kernel word of weight $w$ the three matchings have $3w$ incidences landing at the output vertices. Each vertex receives zero or two, even when some labels coincide. Thus $3w\le2\ell$. A complement of $L$ in $K$ has dimension $p$, with all nonzero weights at least $\delta+2$. The transpose gives the same inequality for $q$. At least one quotient is nonzero, so $\ell\ge 12$ for $\delta=6$ and $\ell\ge21$ for $\delta=12$.

A $b$-dimensional binary subspace with minimum weight $a$ satisfies $(2^b-1)a\le 2^{b-1}\ell$ for $b>0$, by summing weights coordinate by coordinate. We use this also for subspaces of a complement.

### Block rank bound

Consider the right base graph with $s\ge2$. A triple edge would be an isolated component. Hence each block row and column has at least one single edge, acting as an isomorphism on the local quotient. Select rows successively, each time choosing a single edge in a column missed by all earlier rows. If $b$ rows are selected, the resulting triangular submatrix gives rank at least $bp$. Transposing gives at least $bq$ for the dual map. Therefore

$$
 k\le (s-b)(p+q).
$$

For $s\ge4$ the first row misses a column, giving $b\ge2$. For $s=5$, function `check_five` checks $b\ge3$ for every connected base by fixing one matching and trying the other two. The base is connected exactly when the two permutations generate a transitive action. Four steps suffice to reach every vertex along simple directed paths in that case.

* For $\delta=6$ we have $s\le6$. If $s=5$ then $\ell\le14$, so $p,q\le3$ by the weight sum. Thus $k\le12$, below $2n/17$ for $n\ge120$. If $s=6$ then $\ell=12$ and $p,q\le2$, so $k\le16$ at $n=144$.
* For $\delta=12$ we have $s\le3$. If $s=3$ then $\ell\le24$ gives $p,q\le2$, since $7\cdot14>4\cdot24$. Thus $k\le8<n/12$ for $n\ge126$.
* For $s=1$ both supports generate the regular action. Coinciding labels in either triple give an invertible block and $k=0$. The [regular calculation](regular.md) proves the sharper rate ceiling $3/28$ for $d>6$ and $d\le10$ at rate at least $1/12$ in this branch. It also gives a cyclic equality example at $3/28$.

### Finite enumeration of the remaining graphs

The code in `census.py` uses the group tables constructed in [the regular calculation](regular.md). Here $h\le36$. It omits $\ell=16,32$ only for $r=1,2$. Then $D$ is a 2-group. If a local kernel were nonzero, the opposite regular action would permute its odd number of nonzero vectors in orbits of power-of-two size, with a fixed vector among them. Such a vector is constant on each of the $r$ fibers. The map on constants is the one-by-one identity for $r=1$ or the swap for $r=2$ after aligning the doubled edges. Both are invertible.

1. Generate all cubic bases by fixing one matching and trying all unordered pairs of the other two, including repetition. For $r=1$ take three parallel edges. For $r=2$ the only connected shape up to row and column permutations has multiplicities $((2,1),(1,2))$. Larger bases are sorted up to permutations of rows and columns. A spanning tree leaves $r+1$ free labels. Try every generating tuple up to a common group automorphism on the first factor. This is safe since the second factor ranges over all labels.
2. The required $k$ is the smallest integer strictly above $3n/28$ for $n\le72$ and $\delta=6$. For $72<n\le144$ use the smallest integer at least $2n/17$. For $\delta=12$ use the smallest integer at least $n/12$. Apply the triangular bound with the minimum pivot count over possible second shapes. First use local nullity as an upper bound on both quotient dimensions. Then enumerate the local kernel words and take the rank of the short ones. **Every first factor passing the quotient bound has zero short-word spans on both sides.** The program checks this assertion before using the actual kernels in place of the quotients.
3. For each second shape use its own pivot count $b$. On $K^s,T^s$ the sum of the two ranks must be at most $2sp-k_{\rm required}$, since $p=q$ in the surviving cases. Add one block column at a time, pruning when its accumulated rank plus $bp$ exceeds this budget. On completion check generation and the dual rank, using transposed edges with inverse labels. Every generated column is represented in the ambient binary space, so this computes the ranks directly.
4. For $s=3$ the program checks that only the all-single shape reaches the label search. Its first row and column are identity translations. Eliminating them leaves one identity block and four differences $I+R_g$ in a two-by-two matrix. Each such difference on $K$ bounds the remaining rank from below. The inverse difference on $T$ gives the dual bound. This permits rejecting individual labels whose two ranks plus $2p$ already exceed the budget.
5. Two final equivalences reduce repeated distance checks. For the cyclic group of order four the program checks that both factors are all-single and tries every row and column permutation, normalizing each exponent by $e_{ij}-e_{i0}-e_{0j}+e_{00}$. For order 17 and $r=s=2$, replacing $u$ by $-u$ in $F$ changes $c$ to $c-u$ by shifting column zero. Replacing $v$ by $-v$ changes $c$ to $c-v$ by shifting row one. Swapping the two rows and the two columns and normalizing the single edges interchanges $u,v$ while keeping $c$. These operations can be applied independently to each factor. For both cyclic groups the two factors may also be exchanged by permuting the base indices and qubit halves. The same normalization is applied to the explicit witnesses.
6. Expand every retained representative into binary matrices. Verify commutation and compare the full dimension with the predicted one. Elimination in several fixed column orders looks for short logicals. Every exclusion has a directly checked vector outside the opposite row space. When this search misses a weight-six witness, exhaustive equal-syndrome comparison covers all weights through six. The distance-twelve exclusion branch requires a checked vector of weight at most twelve and stops on failure.

### Results and checks

The first count is before testing the local kernel. The pair count includes all labeled pairs reaching the target after the projected rank tests, before the last two cyclic identifications. None of these counts is the number of inequivalent codes.

| Short weight limit | Layers | First factors | Passed local bound | Pairs | Representatives checked on full matrices | No short logical |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 2 | 5,308 | 28 | 896 | 866 | 1 |
| 6 | 3 | 12,307 | 580 | 11,736 | 279 | 1 |
| 6 | 4 | 8,434 | 23 | 1,032 | 1,032 | 0 |
| 12 | 2 | 4,482 | 31 | 16 | 16 | 0 |

The two survivors normalize to the two constructions at the start. The independent program [witness.py](witness.py) builds their matrices directly. Each column of each check has odd weight, so every zero-syndrome vector has even weight. Any support of size at most six splits into two of size at most three. If their syndromes coincide, their difference is trivial precisely when it is in the opposite row span. It suffices to compare to the first member of each syndrome class, by linearity. A general Pauli logical has a nontrivial X or Z component of no larger weight.

| Length | Rank of each check | Supports examined per type | Distinct syndromes per type | Explicit X logical | Explicit Z logical |
| ---: | ---: | ---: | ---: | --- | --- |
| 72 | 32 | 62,269 | 61,909 | 0,1,2,3,4,5,6,7 | 1,8,12,16,25,36,57,67 |
| 136 | 60 | 419,357 | 418,677 | 1,34,37,54,59,68,69,131 | 9,10,65,77,103,106,120,125 |

All comparisons were trivial. The listed supports use zero-based indices and have zero syndrome outside the relevant stabilizer spans. Both distances are exactly eight in each sector.

## Reproduction

Use CPython 3.12 with assertions enabled. The three programs use the standard library. Run them from this directory.

```sh
python -B reglarge.py
python -B census.py
python -B witness.py
```

Compare with [regular.txt](regular.txt), [census.txt](census.txt) and [witness.txt](witness.txt). The first program covers the individually transitive branch. The second checks the remaining cases. The third verifies the two survivors against the saved JSON matrices. The counts of short witnesses by weight depend on the elimination order. The exclusions use the checked syndromes and span tests.

From the repository root the project checks can be reproduced with

```sh
python -B verifiers/phys-0001-qldpc/verify.py submissions/solutions/PHYS-0001/artifacts/flash631-permutation/witness72.json
python -B verifiers/phys-0001-qldpc/verify.py submissions/solutions/PHYS-0001/artifacts/flash631-permutation/witness136.json
```

At repository revision [158b582b](https://github.com/Okidoki9903/unsolved-science/tree/158b582baf8524c489f8025c42cd0e3f1e61ef6f) both matrix checks returned `verified=true`, `distance_status=upper_bound_only`, overall upper bound eight, and `meets_spec_targets=false`. The exact lower bounds and classification require the separate checks above.

## Prior work and references

* [Bravyi et al.](https://doi.org/10.1038/s41586-024-07107-7) give the bivariate bicycle benchmarks. [Lin and Pryadko](https://arxiv.org/pdf/2306.16400#page=9) study two-block group-algebra codes. [Lee, Table 9](https://arxiv.org/pdf/2610.13880#page=47) already rules out the high-distance target for ordinary weight-six group-algebra codes in this range by a census above $kd^2/n=9$. Our argument includes arbitrary joint permutation actions and tests lower scores needed for the sharp rate bounds.
* The group coordinates use the transitive biset decomposition of [Bouc, as given by Webb, Lemma 2.1](https://www-users.cse.umn.edu/~webb/Publications/StratMF2.pdf#page=10). See also [Guemard, Section 4.1](https://arxiv.org/pdf/2404.16736#page=19) for the related covering construction and [Aydin, Tamo and Barg](https://arxiv.org/abs/2606.17268) for coset codes. We keep edge multiplicities explicitly.
* [Tiew and Breuckmann](https://doi.org/10.1109/TIT.2025.3571197) give the 72-qubit example. The 56-qubit parameters also appear in [darylmartis, PR 3032](https://github.com/Okidoki9903/unsolved-science/pull/3032). The code in [PR 4026](https://github.com/Okidoki9903/unsolved-science/pull/4026) uses four terms per side.
* Project searches and obstructions include [shunyaekam, PR 636](https://github.com/Okidoki9903/unsolved-science/pull/636), [rpinho, PR 2070](https://github.com/Okidoki9903/unsolved-science/pull/2070), [Venkat-RJ, PR 3382](https://github.com/Okidoki9903/unsolved-science/pull/3382) and [SkyMason, PR 3761](https://github.com/Okidoki9903/unsolved-science/pull/3761). The local kernel and weighted matching arguments in PR 3382 are particularly relevant. The quotient by the span of short words and the two projected ranks let us treat arbitrary supports on both sides and determine equality.

## Limitations

This is a finite reduction for PHYS-0001. It covers the displayed commuting triples, including square lifted products with three matching edges per row and column on each side after normalizing one matching. It leaves open more general cancellations where only the sums commute, other check patterns, asymptotic growth, decoder performance and circuit noise thresholds. Neither example reaches rate 0.15. We claim no unrestricted record or priority for the 136-qubit parameters. The orbit argument and proof of coverage are written mathematics, with executable finite computations. The project verifier checks single matrices only.

# An obstruction to integral four by four multiplication on the canonical 48-product components

## Question and scope

Can the canonical rational algorithm with 48 products reach an integral algorithm while staying on an irreducible component through the given point? The answer is **no**. In [PR 555](https://github.com/Okidoki9903/unsolved-science/pull/555), fixing 32 individual products led to a residual tensor of format $8\times8\times8$. Here **all 48 products may move**. We restrict the search to irreducible components through the published point. The residual itself has rank exactly 17 over the integers and over the two-element field, with no restriction on how it is decomposed.

Let $T$ be the tensor for ordinary $4\times4$ multiplication, in row-major output coordinates. Let $X$ be the complex affine algebraic set of **ordered** lists of 48 triples $(A_i,B_i,C_i)$ of $4\times4$ matrices satisfying

$$
\sum_i A_i\otimes B_i\otimes C_i=T .
$$

Here a matrix in a tensor product stands for its 16 entries. Zero terms and separate factor scalings are allowed. Let $p$ be the canonical list of [Dumas, Pernet, Sedoglavic, Stapleton and Tichavský, Section 2.2](https://arxiv.org/html/2609.12027v2#S2.SS2), using the [pinned PLinOpt files](https://github.com/jgdumas/plinopt/tree/a539243938203fd1d2104a820930e8902df4aad7/data). The **distinguished** positions are the 32 whose factors there have integer entries. The other positions are the first column of [omitted.txt](omitted.txt), indexed from one.

**Theorem.** On every irreducible component of $X$ containing $p$, there is no point at which all 48 individual summand tensors have rational entries with odd denominators. In particular there is no integral point in this sense. Denominators are taken after cancellation in each entry of each summand.

**Reduction.** Suppose an irreducible component of $X$ containing $p$ contains a point whose 48 individual summand tensors have integer entries. Then one of the three integer tensors $F_{000},F_{022},F_{012}$ defined by [signed.py](signed.py) has an integral decomposition of length at most 16. Conversely, any such decomposition gives a valid integral 48-product identity, possibly on a different component. The three tensors become equivalent over $\mathbb F_2$ to the residual in PR 555.

By the [finite proof](binary.md), the common binary tensor has rank **17**. This contradicts the required length of 16. The same contradiction for odd denominators uses only the binary incidence pattern, as detailed below. For the specific residual of PR 555, its 17-term integer witness also gives the matching upper bound over both rings. We do not need integer upper bounds for the other two representatives.

The bound is specific to these components. It does not settle rank 47 over the rationals or produce an integral rank-48 algorithm. The component restriction in the forward direction includes limit points within a component. It does not cover a switch to a different component through an intersection. Reordering products or rescaling their three factors with product one carries the statement to the corresponding components through the re-ordered or rescaled point.

## How to describe the 32 positions

Use three vector spaces of dimension four. The pairing on a summand is $\tau(A,B,C)=\operatorname{tr}(ABC^{\mathsf T})$. It is a linear functional of the summand tensor. We use column vectors and write $uv^{\mathsf T}$ for an outer product. In each space take eight vectors and eight covectors. For a skew-symmetric $4\times4$ matrix $P$ with all off-diagonal entries nonzero and nonzero determinant, list these as the rows of

$$
L=\begin{bmatrix} I\\ P\end{bmatrix},\qquad
H=\begin{bmatrix} I\\ P^{-\mathsf T}\end{bmatrix}_{\!\pi},
\qquad
\pi=(6,4,5,3,2,0,1,7).
$$

The subscript reorders rows by zero-based images. A row of $L$ is transposed when used as a column. Write $(a,f),(c,b),(e,d)$ for the three pairs of lists, each with its own $P$. For a vector $u$ and a covector $v$ write $u\cdot v$ for their pairing.

Make an arrow $i\to j$ when row $i$ of $L$ pairs nontrivially with row $j$ of $H$. Before reordering, the nonzero pattern consists of identity patterns on the two diagonal blocks and all off-diagonal entries on the other two blocks. Indeed the inverse of an invertible skew matrix of order four has off-diagonal entries equal up to sign to complementary entries divided by the Pfaffian. The arrow set is the same for all three spaces.

For each directed triangle $(x,z,y)$, meaning $x\to z\to y\to x$, take

$$
\frac{(a_x b_y^{\mathsf T})\otimes(c_z d_x^{\mathsf T})\otimes(f_z e_y^{\mathsf T})}
{(a_x\cdot f_z)(c_z\cdot b_y)(e_y\cdot d_x)} .
$$

Thus $\tau=1$ for every such term. The 32 triangles in the order used at $p$ are listed as `TRI` in [component.py](component.py). The checker verifies directly that every arrow has a unique completing triangle. For fixed $z$ the four pairs $(x,y)$ obtained in this way form a matching, with no arrows $y\to x'$ between different matched pairs. It also checks the 48 individual tensors against the pinned data when the three source files are supplied. The row lists describe lines, so signs and scalar multiples cancel in the displayed formula.

### The missing tensor always has three small spaces

Contract the first matrix slot with $f_j c_j^{\mathsf T}$. A contributing term must have $x\to j\to y$. As $y\to x$, uniqueness forces $z=j$. The two corresponding factors in the denominator cancel. What is left, with the fixed factors $c_j,f_j$ separated out, is

$$
\sum_{(x,j,y)} \frac{e_y d_x^{\mathsf T}}{e_y\cdot d_x}=I.
$$

Indeed the four matched vectors and covectors are biorthogonal up to their nonzero diagonal pairings. This is exactly the contraction of $T$. Rotating the three spaces gives the other two cases, with the third slot transposed in the trace convention.

Thus the residual lies in $W_1\otimes W_2\otimes W_3$, where the spaces are the joint kernels of the following eight covectors in each slot, for $0\le j<8$.

| Slot | Covectors |
|---|---|
| 1 | $f_j c_j^{\mathsf T}$ |
| 2 | $b_j e_j^{\mathsf T}$ |
| 3 | $a_j d_j^{\mathsf T}$ |

Each has dimension eight near $p$. The code checks rank eight at the base point and verifies the embeddings from PR 555 span the kernels. Independence persists where the corresponding minors are nonzero.

## Why all 48 terms can move

The following step is needed because searching only decompositions that keep the 32 indicated products fixed can miss other integer points.

### An auxiliary family and its local coordinates

Use a family $\phi(u)$ of ordered triples of factors. The 32 distinguished summands are the triangles above. We allow the following parameters.

* Vary two entries of each skew matrix, keeping entries $01,02,03,12$ fixed at their base values and varying $13,23$. This gives six parameters.
* Apply a common change of basis in each of the three four-dimensional spaces, acting on covectors by the dual inverse. Normalize one nonzero matrix entry per change of basis to one near the identity. This gives 45 parameters.
* Choose two nonzero factor scales per distinguished term, multiplying the third factor by the inverse of their product. There are 64 such parameters.
* Allow each of the other 16 triples to have arbitrary vectors in the three current $W_i$, in local bases. This gives $16\cdot3\cdot8=384$ parameters.

For the common bases take the chosen representatives of the projective transformations. Scalar matrices would have contributed only factor scales. Transport the $W_i$ by the same basis changes as the factors. A basis of each kernel can be chosen rationally by solving eight equations with a fixed nonzero minor. Arrange fixed initial scales so that the base parameter maps to $p$. The checker verifies membership of the 16 triples by the embeddings. These 499 parameters describe an auxiliary family in an ambient space of dimension $48\cdot3\cdot16=2304$. Most points in this family need not solve the multiplication equations.

There is a rational local left inverse $\rho$ to $\phi$, defined on an ambient neighborhood of $p$. Here are details of its construction.

1. Recover each vector line from one occurrence of its label. Take a nonzero row or column of the appropriate matrix factor, choosing it once at $p$. Use ratios in a fixed nonzero coordinate. For each of the three spaces the first four vector lines form a basis. Write the remaining four in that basis, with arbitrary initial row scales.
2. The resulting four by four array is a row and column rescaling of $P$ on the family. Restore its entries at $01,02,03,10,20,30,12$ to their prescribed values. As edges between four row and four column indices these seven positions are a tree, so division along the tree determines all rescalings up to one common reciprocal factor. This recovers the two free entries and the relative scales of the four basis vectors. Fix the remaining scalar by the chosen normalization of the change of basis.
3. Read off the two scales per triangle by ratios of nonzero entries, and extract the other 48 vectors' kernel coordinates using fixed invertible minors. Off the family use the same formulas, ignoring the unused entries. All denominators are nonzero at the base point.

In particular $D\phi$ has rank 499 there.

### The transverse derivative

Let $f$ send the 2304 scalar inputs to the sum of their tensors minus $T$. For the current parameters let $Q(u)$ be a linear map with kernel $W_1\otimes W_2\otimes W_3$. It can depend rationally on $u$ by extending the 512 basis columns to a basis with fixed coordinate columns, then projecting off the first 512. By construction $Q(u)f(\phi(u))=0$ identically.

Append to $Df(p)$ the 512 tensor products of columns of the three integer embeddings in PR 555. The rank of this augmented matrix modulo three is **2317**. To reproduce the computation, differentiate one summand in one vector entry by replacing the corresponding factor by a coordinate vector. The other two vectors stay as they were. All denominators in the certificate are powers of two. The rank check uses bit sets for the entries one and two and elimination modulo three. Thus the rank in characteristic zero is at least 2317. The embeddings are split injections, so

$$
\operatorname{rank}\bigl(Q(u_0)Df(p)\bigr)\ge 2317-512=1805,\qquad \phi(u_0)=p.
$$

Differentiating the identity above at $u_0$ kills the derivative of $Q$ since $f(p)=0$. Thus the kernel contains $\operatorname{im}D\phi$, of dimension 499. Since $2304-499=1805$, this inclusion is equality.

### From one point to every component through it

Put $r(v)=\phi(\rho(v))$. For a solution $v$ near $p$, both

$$
Q(\rho(v))\bigl(f(v)-f(r(v))\bigr),\qquad \rho(v)-\rho(r(v))
$$

vanish. Factor their stacked expression as $K(v)(v-r(v))$ by taking the difference one coordinate at a time. For a rational function with nonzero denominator this uses ordinary polynomial differences after clearing the two denominators. At $p$ the two blocks of $K$ are $Q(u_0)Df(p)$ and $D\rho(p)$. The first block has kernel $\operatorname{im}D\phi$, and the second is injective on that image by $\rho\phi=\mathrm{id}$. Hence a 2304-row minor of $K$ is nonzero at $p$.

Where this minor and the specified denominators are nonzero, every solution satisfies $v=r(v)$. This is a Zariski-open neighborhood, meaning only polynomial zero sets were removed. Its intersection with every irreducible component through $p$ is dense there. Polynomial identities on the distinguished terms therefore hold throughout each such component.

In particular each distinguished tensor is simple in **six** slots of length four, has $\tau=1$, shares the specified vector and covector lines with the other occurrences of its labels, and satisfies the zero pairings for every missing arrow. To see that these conditions pass to the boundary, use the two by two minors of each single-slot flattening for simplicity. For repeated lines take all minors between columns of the corresponding flattenings of the two tensors. For a missing arrow contract the corresponding slots of two occurrences and set the entire resulting array to zero. These are polynomial equations. The trace condition prevents any distinguished tensor from vanishing, so the line interpretation remains valid. Every required nonzero pairing occurs in a triangle and hence stays nonzero.

## The integer restriction

Take an integral point in the sense of the theorem. A nonzero integral tensor simple in six slots can be written as an integer times a tensor product of six primitive integer vectors. Indeed each slot line is rational, as seen from a nonzero column of its flattening. Choose a primitive generator in each. Pairing with integer covectors taking value one on those generators shows that the remaining multiplier is an integer.

Choose generators consistently across shared lines. Trace one now forces both the multiplier and all three pairings in each triangle to be $\pm1$. Every arrow occurs, so all incident pairings are units. The missing pairings are zero by the component argument.

Undo the row permutation of the dual lines. In each of the three spaces the first four vector and first four dual lines have a diagonal pairing matrix with entries $\pm1$. Hence both are unimodular bases. Use them as coordinate basis and dual basis, choosing signs. The remaining vectors form a matrix $P$ with zero diagonal and off-diagonal entries $\pm1$. The remaining covectors have the same pattern. Their pairing with $P$ is again diagonal with entries $\pm1$, so after signs they form $P^{-\mathsf T}$. In particular $|\det P|=1$.

Use row and column signs to set the seven tree entries above to $+1$. Then

$$
P=\begin{pmatrix}
0&1&1&1\\
1&0&1&a\\
1&b&0&c\\
1&d&e&0
\end{pmatrix}.
$$

The zero diagonal of $P^{-1}$ forces $b=-1,d=-a,e=-c$ by the principal cofactors. The determinant is $-(a-c-1)^2$. Thus the only choices for $(a,c)$ are $(-1,-1),(1,-1),(1,1)$, indexed by $0,1,2$. [signed.py](signed.py) also enumerates the 32 sign possibilities directly with integer determinants and verifies the inverse condition.

This leaves 27 ordered triples of frames. Two simultaneous label permutations preserving the triangle list are

| $x$ | $z$ | $y$ |
|---|---|---|
| 20136457 | 20136457 | 20136457 |
| 10235467 | 02134657 | 21036547 |

The strings give images of $0,\ldots,7$. In a space the vector and dual permutations come from successive columns of this table, cycling back after $y$. For each transformation the checker exhibits unimodular coordinate changes matching all vector and dual lines up to signs. Normalizing by trace cancels those signs. We can also rotate the three spaces since $\operatorname{tr}(ABC^{\mathsf T})$ is cyclic in $A,B,C^{\mathsf T}$. In output coordinates a rotation takes $(A,B,C)$ to $(B,C^{\mathsf T},A^{\mathsf T})$.

Under these operations the representatives $000,022,012$ cover 6, 18 and 3 labelled cases, respectively. The published 32 positions normalize to $022$. These are at most three targets. There is no requirement that each one occurs in a solution on the starting component.

### Constructing the residuals in both directions

For any representative subtract its 32 normalized products from $T$. In each of the three remaining spaces solve the eight annihilator equations using a minor of determinant $\pm1$. Projection to the eight free coordinates gives the three modes of the new tensor $F_s$. The checker supplies integer lift matrices with identity on those free coordinates and verifies the lifted identity on all 4096 entries.

Projecting the other 16 terms of an integer solution yields an integral decomposition of $F_s$. This step uses only linear projection, so the individual factors need not lie in the kernels at a boundary point. In the reverse direction lift a decomposition of $F_s$ by the checked matrices and append the corresponding 32 terms. The function `core_of(seed)` returns the tensor and its three lift matrices for a representative given as a triple of digits.

Modulo two all three frames have the same signs erased. The same eight free coordinates work in each case. The checker compares the three tensors to the free-coordinate projection of the original residual modulo two. On the three embeddings of PR 555 this projection has determinants $1,-1,-1$, respectively. Thus all three binary tensors are isomorphic to that earlier binary residual. This is where the [lower bound](binary.md) applies.

### Odd denominators

The obstruction also holds if every individual summand tensor has rational entries with odd denominators. Clear odd denominators when selecting primitive vectors on the six lines of a distinguished term. Its multiplier has odd denominator by the same contraction argument as before. Since the trace is one, all three pairings are odd and the multiplier reduces to one modulo two. Thus in each space the first four vector lines and first four dual lines give dual bases after reduction. The remaining incidence entries have the same zero and one pattern as in the integral case. This argument only needs the binary frame. It does not classify the rational frames by signs.

Reduce the entire identity modulo two. Each remaining simple tensor stays simple or becomes zero, since all its two by two flattening minors vanish. After a binary change of bases the 32 distinguished terms are the same as before. Projecting onto the free coordinates gives the earlier binary target up to the invertible changes just checked. This expresses a tensor of binary rank 17 using at most 16 simple tensors, which is impossible.

## Prior work and limitations

* [PR 555](https://github.com/Okidoki9903/unsolved-science/pull/555) supplied the fixed residual, its integral retractions and a 17-term integer example. We use that tensor unmodified for the binary test. Its integer rank is exactly 17. In particular, retaining those 32 products requires at least 49 products in total over the integers.
* [Li, Wang and Hu](https://arxiv.org/abs/2607.15069) parameterize a family of rational algorithms. [Agarwal](https://arxiv.org/abs/2609.13596) proves local replacement bounds, including the need to change at least thirteen summands for a shortening of the decomposition studied there. Our component statement permits every position to change and uses a different restriction on where the new point lies.
* [PR 562](https://github.com/Okidoki9903/unsolved-science/pull/562) and [PR 3371](https://github.com/Okidoki9903/unsolved-science/pull/3371) study how many canonical terms can become integral under a common change of bases. [PR 2324](https://github.com/Okidoki9903/unsolved-science/pull/2324) tests local moves from the fixed 17-term example. [PR 3401](https://github.com/Okidoki9903/unsolved-science/pull/3401) tests lifting particular binary algorithms. The finite argument here starts with any putative binary decomposition of the smaller tensor.

An integer algorithm of length 48, if it exists, must lie elsewhere. The argument leaves open both that search and the unrestricted rational rank of $T$. It also leaves open the possibility of a rational shortening on these components with even denominators.

## Reproduction

From the artifact directory with Python 3.12 and NumPy 2, run

```text
python -B component.py
python -B signed.py
python -B binary.py
```

The three commands work offline in the repository. They read the [residual file](../aghilliotti-integral-rank48-residual-reduction/residual_8x8x8.json) and the [17-term integer witness](../aghilliotti-integral-rank48-residual-reduction/integer17.json) of PR 555. The [omitted term table](omitted.txt) records each one-based position, a sign and three vectors of length eight. The contribution in compressed coordinates is the outer product of the three vectors times the sign divided by four. The first command reconstructs the 32 distinguished terms and the projected 16 terms, checks $T$ entry by entry and computes the augmented derivative rank. The second checks the signs, orbit coverage and lift identities. The third checks the integer witness and both parts of the [binary proof](binary.md), including the code classification in [distance.py](distance.py).

For a separate comparison to the source, place the three files `4x4x4_48_canonical_{L,R,P}.sms` from [PLinOpt revision a5392439](https://github.com/jgdumas/plinopt/tree/a539243938203fd1d2104a820930e8902df4aad7/data) in one directory. Pass that directory to `python -B component.py` as its only argument. The [reader from PR 555](../aghilliotti-integral-rank48-residual-reduction/verify_reduction.py) checks all three SHA-256 digests. We ran this comparison and checked equality of all 48 individual summands. The arithmetic checks use integer elimination and exact fractions. The algebraic argument about components is a written proof.

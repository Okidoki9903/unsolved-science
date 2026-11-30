# Every weakly Rickart star ring embeds in a Rickart star ring preserving right projections

Thakare and Waphare ask whether a weakly Rickart star ring embeds into a Rickart star ring with preservation of annihilating right projections. The answer is yes for every weakly Rickart star ring. The source is *Indian Journal of Pure and Applied Mathematics* **28** (1997), 189–195, Introduction, p. 189, which attributes the question to Berberian's *Baer Star-Rings*, p. 33. More, Khairnar and Waphare restate the same question as Problem 1 on p. 180. [Thakare–Waphare scan, PDF p. 1](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/20005a18_189.pdf#page=1) · [Berberian](https://doi.org/10.1007/978-3-642-15071-5) · [More–Khairnar–Waphare, PDF p. 2](https://www.ieja.net/files/papers/volume-37/12-IEJA1424-1.pdf#page=2)

Let $R$ be an associative ring with involution, possibly without identity. A projection is a self-adjoint idempotent. A projection $p=\operatorname{RP}_R(x)$ satisfies $xp=x$ and $xy=0\Rightarrow py=0$ for all $y\in R$. The converse $py=0\Rightarrow xy=0$ follows from $xp=x$. The right projection is unique: if $p,q$ are right projections of $x$, then $x(p-q)=0$, so $p(p-q)=q(p-q)=0$. Hence $p=pq$ and $q=qp$; taking adjoints of the second identity gives $q=pq=p$. Weakly Rickart means that each $x$ has a right projection. In a unital ring, the annihilator of such an $x$ equals $(1-p)R$, so the unital weakly Rickart condition is exactly the Rickart condition.

## Projection order and corners

Order the projections by $p\le q$ if $pq=p$, which also implies $qp=p$ by taking adjoints. This order is directed. For projections $p,q$, set $a=q-qp$ and $r=\operatorname{RP}_R(a)$. Since $ap=0$, we have $rp=0$, hence also $pr=0$. The identity $ar=a$ then gives $qr=q-qp$. Thus $p+r$ is a projection and
$$
p(p+r)=p,\qquad q(p+r)=qp+qr=q.
$$
For each $x$, a common upper bound of $\operatorname{RP}_R(x)$ and $\operatorname{RP}_R(x^*)$ is a two-sided unit for $x$. It follows that for any finite list of elements there is a projection $p$ such that for every $e\ge p$ one has $exe=x$ for every $x$ in the list.

For $e$ a projection, the corner $R_e=eRe$ is a unital star ring with identity $e$. If $x\in R_e$ and $p=\operatorname{RP}_R(x)$, then $x(p-pe)=0$, so $p(p-pe)=0$. Thus $pe=p$ and $ep=p$, which put $p$ in $R_e$. The defining right projection identities then restrict to $R_e$. In particular, each $R_e$ is Rickart and $p=\operatorname{RP}_{R_e}(x)$. This corner property is also used in the 1997 source on p. 190. [Thakare–Waphare, PDF p. 2](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/20005a18_189.pdf#page=2)

## Reduced product

Let $S$ be the quotient of $\prod_e R_e$ by the congruence of equality on a tail of the projection order. Explicitly, $(x_e)_e\sim (y_e)_e$ means that some projection $p$ has $x_e=y_e$ for every $e\ge p$. Directedness makes the intersection of any two tails contain a tail. This proves transitivity and compatibility with the ring operations and involution. The class of $(e)_e$ is the identity of $S$.

For $x=[(x_e)_e]\in S$, let $p_e=\operatorname{RP}_{R_e}(x_e)$. The class $p=[(p_e)_e]$ is a projection and satisfies $xp=x$. If $xy=0$ for $y=[(y_e)_e]$, then $x_e y_e=0$ on a tail, and on that same tail $p_e y_e=0$. Hence $py=0$. Consequently $p=\operatorname{RP}_S(x)$, and its complement $1-p$ generates the right annihilator of $x$. This proves that $S$ is Rickart.

Define $i:R\to S$ by $i(x)=[(exe)_e]$. Each compression preserves addition and the involution. On a common tail for $x$ and $y$, their compressions equal $x$ and $y$ in $R_e$, and the compression of their product equals $xy$. Thus $i$ is multiplicative. If $i(x)=i(y)$, intersect the equality tail with a common tail on which both compressions are exact. Evaluation at a projection in this intersection gives $x=y$.

Finally, if $p=\operatorname{RP}_R(x)$, then $x\in R_e$ on a tail and the corner property gives $p\in R_e$ and $\operatorname{RP}_{R_e}(x)=p$ there. Hence $i(p)=\operatorname{RP}_S(i(x))$ by the same coordinatewise verification. This proves the unrestricted embedding with preservation of right projections.

## Prior results and verification

Berberian's partial construction applies to a torsion-free star algebra over an involutory integral domain. Thakare and Waphare weaken the scalar hypothesis in Theorem 2 and treat nonzero ring characteristic in Theorem 7. More, Khairnar and Waphare give a further sufficient scalar-annihilator boundedness condition using the quotient of a scalar unitization in §2, and Khairnar and More still state it as Problem 1 on p. 2. Herrmann and Niemann use directed corners and ultraproducts of inner-product spaces for representation problems of star-regular rings. The reduced product here uses only the weakly Rickart hypothesis, and its target can be larger than a scalar unitization. The source asks for a star-ring embedding preserving right projections. A scalar unitization or an embedding as an ideal would add a condition to the stated question. [1997 scan](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/20005a18_189.pdf) · [2025 journal article](https://doi.org/10.24330/ieja.1518558) · [Khairnar–More, Problem 1](https://arxiv.org/pdf/2508.20842#page=2) · [Herrmann–Niemann, Fact 3.4 and Corollary 6.6](https://arxiv.org/abs/1908.00304)

The Lean theorem `RickartEmbedding.berberian_question` quantifies over any nonunital ring with involution satisfying the right projection condition. It constructs a unital star ring whose principal right annihilators are projection-generated and an injective nonunital ring homomorphism preserving the involution and every right projection. `rightProjection_unique` verifies that the projection predicate gives the unique projection in both rings. The theorem compiles with Lean 4.36.0 and reports only `propext`, `Classical.choice`, and `Quot.sound`. Replay from the repository's `formal/` directory using `lake env lean ../submissions/solutions/FORM-20648/artifacts/aghilliotti-rickart-embedding/RickartEmbedding.lean` with the pinned Mathlib checkout.

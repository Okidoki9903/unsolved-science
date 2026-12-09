# Prime-order automorphisms of a possible conference graph on 145 vertices

**Theorem.** If a conference graph on 145 vertices exists, every prime divisor of its automorphism group is in {2, 3, 5, 7}. An order-seven element must fix 5 or 19 vertices, and an order-five element must fix 5, 15 or 25. In every automorphism, the number of cycles of each length greater than one is even. In particular its automorphism group lies in the alternating group and cannot act transitively.

The general argument also excludes the largest prime from the automorphism group of a conference graph whose order is a product of two distinct odd primes. More generally, if v = mp with p prime, m > 1 odd and nonsquare, and p > m + 1, then p cannot divide the automorphism group. Under these hypotheses every nontrivial cycle length has even multiplicity in every automorphism.

## General bounds

Write A for the adjacency matrix and set S = J − I − 2A. The conference parameters are k = (v−1)/2, λ = (v−5)/4 and μ = (v−1)/4. Substituting A² = (k−μ)I + (λ−μ)A + μJ gives S² = vI − J and S1 = 0.

Let P represent an automorphism of prime order p, with f fixed vertices and r cycles of length p. It commutes with S. Two vertices x and Px in the same moved orbit have identical adjacencies to the fixed vertices. The symmetric difference of their neighborhoods has size at least 2(k−μ) = (v−1)/2. This proves f ≤ (v+1)/2.

**Spectral trace on the fixed vertices.** Write T for the principal fixed-vertex block of S and B for the block from fixed to moved vertices. The columns of B are constant within each moved orbit, so B has rank at most r. The fixed block of S² gives

    T² + BBᵀ = vI_f − J_f.

On the subspace of vectors in the kernel of Bᵀ orthogonal to the all-ones vector, the quadratic form of T² is v times the squared norm. This subspace has dimension at least max(0, f−r−1). Because T² is positive semidefinite, extending an orthonormal basis of that subspace gives

    v max(0, f−r−1) ≤ tr(T²) = f(f−1).                  (1)

**Cyclotomic parity.** Over K = Q(ζₚ), the eigenspace of P for the primitive p-th root ζₚ has dimension r, one from each p-cycle. It lies in the kernel of J and is preserved by S. If √v is outside K, the polynomial X²−v is irreducible over K, and this eigenspace, with S as multiplication by X, is a vector space over the quadratic extension K(√v). Its K-dimension r is even. This includes p = 2 with K = Q. The standard ramification fact used here is that only primes dividing d ramify in Q(ζ_d). If v is nonsquare, every prime in its squarefree part ramifies in Q(√v).

## The 145-vertex case

The quadratic field Q(√145) ramifies at both 5 and 29, so every prime order gives an even r. Checking v = f + pr, the fixed-count bound and (1) leaves exactly the following four types for primes at least eleven.

| p | r | f | Fixed-vertex degree within the fixed set |
|---:|---:|---:|---:|
| 11 | 12 | 13 | 6 |
| 17 | 8 | 9 | 4 |
| 23 | 6 | 7 | 3 |
| 71 | 2 | 3 | 1 |

A fixed vertex is adjacent to every member or no member of each moved orbit. If it is adjacent to `a` moved orbits, its degree within the fixed set is 72−pa and lies between 0 and f−1. This gives the degrees in the table. Orders 23 and 71 would make the sum of fixed-set degrees odd, which is impossible.

For p = 11 or 17, each fixed vertex is adjacent to half the moved orbits. Two fixed vertices have 35 or 36 common neighbors in the whole graph. At most 6 of them for p = 11, or 4 for p = 17, lie in the fixed set. Common moved neighbors come in blocks of p. Their orbit sets therefore intersect in exactly 3 of the 12 orbits for p = 11, or 2 of the 8 for p = 17. Center the 0–1 indicator vector of each orbit set by subtracting the constant vector with entries 1/2. These give f pairwise orthogonal nonzero vectors in dimension r−1, impossible for both (f,r) = (13,12) and (9,8). The same arithmetic leaves f in {5,19} for p = 7 and f in {5,15,25} for p = 5.

For an arbitrary automorphism of order e, the prime exclusion gives 29 ∤ e. On each primitive d-th root eigenspace of P, for d > 1 dividing e, apply the same quadratic-field argument. The eigenspace dimension counts cycles whose length is a multiple of d, so each of these counts is even. Subtract counts for larger multiples in descending order. The number of cycles of every length greater than one is even, as claimed.

## Composite orders mp

Under the stated hypotheses, v = mp is nonsquare. Its squarefree part contains p and a different prime from m. Thus r is even for a possible order-p automorphism. Since m is odd, f is an odd multiple of p, so f ≥ p. Inequality (1) implies

    f(v+1−f) − v(r+1) ≤ 0.

The expression on the left increases as f increases up to (v+1)/2, since f(v+1−f) increases there and r=(v−f)/p decreases. At f=p its value is p(m−1)(p−m−1)>0, a contradiction. This applies to a product of two distinct odd primes by taking p as the larger prime and m as the smaller. Transitivity would force the automorphism-group order to be divisible by v. Also, with p excluded, p does not divide the order of any element. The same primitive-eigenspace argument then gives even multiplicities of all nontrivial cycle lengths.

## Scope and replay

Brouwer's table lists order 145 as an unresolved existence case. The claim here excludes symmetry types, leaving existence of the graph itself open. The cyclotomic argument uses the usual commuting permutation and adjacency matrices from strongly regular graph automorphism theory. The earlier thesis records the order-13 exclusion at v=65. The product-order consequence above gives an elementary proof through the fixed-block trace inequality and is included for context. [Parameter table](https://aeb.win.tue.nl/drg/graphs/srg/srgtab101-150.html) · [Babai on strongly regular graph automorphisms](https://doi.org/10.1016/j.jalgebra.2014.09.007) · [Earlier order-65 result](https://spectrum.library.concordia.ca/id/eprint/976720/1/NR63369.pdf#page=86)

Run `python3 verify.py` with Python 3.9 or newer. It reproduces the table by two integer enumerations, checks the four remaining cases directly, and checks the product-order inequalities on 216 sample instances. The proof of the general bounds is above.

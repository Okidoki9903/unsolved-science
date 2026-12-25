# A sharp distance ceiling for two-block quantum codes with one commuting support

**Theorem.** Let G be any finite group. On the binary vector space with basis G, let A be the sum of the three left translations by 1, u, v, and B the sum of the three right translations by 1, x, y. The three terms in each sum are distinct. Suppose u and v commute and x and y do not commute. Form the CSS code with check matrices

    HX = [A   B],     HZ = [Bᵀ   Aᵀ].

If its rate is at least 3/20, its quantum distance is at most 6. The conclusion also holds with the roles of left and right exchanged, by inverting the group coordinates and exchanging blocks. There is no restriction on group order, normality or connectedness.

The ceiling is sharp. A mixed-support instance on SmallGroup(36,11) has parameters [[72,12,6]], as checked by the repository’s exact distance verifier.

The theorem rules out this choice of supports for a growing-distance family in PHYS-0001. It gives an upper bound on distance. It neither constructs a threshold-achieving code nor bounds codes with two noncommuting supports. The proof uses a finite calculation, with inputs, counts and a separate full-matrix audit given below.

## 1. Pass to one orbit

Write H = ⟨u,v⟩, K = ⟨x,y⟩ and h = |H|. Left and right translations commute. Each double coset HgK gives an independent CSS component. The full rate is the length-weighted average of component rates, and a logical operator in one component is a logical operator of the whole code. Choose a component with rate at least 3/20.

Let t be its number of sets of the form Hw. The component has N = ht positions in each half. Right multiplication by K acts transitively on those t sets. The stabilizer of Hg in K is J = K ∩ g⁻¹Hg; it embeds in H by conjugation and t = [K:J]. If t = 1, K embeds in the abelian group H. Thus t > 1.

Let U = ker A on this component and let U' = ker Aᵀ. Both split into t local kernels of dimension ν, one on each regular H-orbit. Transposition on a local kernel amounts to inverting H coordinates. Commutation gives B(U) ⊆ U. Transposition gives Bᵀ(U') ⊆ U'. Set

    e  = dim ker(B restricted to U)
    e' = dim ker(Bᵀ restricted to U').

The left kernels of HZ and HX have dimensions e and e' respectively, so k = e + e'. Moreover (w,0) for w in U is a nontrivial Z logical precisely when w lies outside B(U). Indeed, a boundary in this form must be (Bz,Az) with Az = 0. The corresponding X statement uses (0,w) for w in U' and the image Bᵀ(U'). Hence if both local kernels have bases of weight at most D, positive k forces a logical of weight at most D. This quotient argument also occurs for binomial blocks. [Prior binomial bound](https://github.com/Okidoki9903/unsolved-science/pull/561)

## 2. A rate bound on one local kernel

On U the images of any basis vectors supported at one H-orbit meet at most three output H-orbits. At each output, the three predecessor orbits cannot all coincide. The identity term would then make that orbit fixed by both x and y, contradicting transitivity and t > 1. At least one predecessor occurs just once. Its contribution is an isomorphism of local kernels, so projection of B(U) onto each output orbit has dimension ν.

Choose a basis of B(U) from images of local basis vectors. Each selected vector contributes at most one to projection dimension at each of at most three orbits. Summing the projection dimensions gives tν ≤ 3 rank(B|U). The same argument applies to the inverse translations on U'. Thus

    k/(2ht) ≤ (2/3) ν/h.

The required rate forces ν/h ≥ 9/40.

## 3. Exhaust the abelian support

Write H as ℤ²/L with u,v the images of the two coordinate generators. The lattice has index h. The dimension ν also equals the dimension of the quotient of the group algebra by multiplication by 1+u+v, since the multiplication map is square. In this quotient v = 1+u. Thus it is a quotient of the localization of F₂[X] at X and 1+X. Every nonzero lattice relation (i,j) supplies the polynomial

    X^max(i,0) (1+X)^max(j,0) + X^max(-i,0) (1+X)^max(-j,0).

It is nonzero by the distinct irreducible factors X and 1+X and has degree at most max(|i|,|j|,|i+j|). Quotienting by that polynomial, localizing, and taking a further quotient give ν at most that degree.

The unit ball of this norm is a centrally symmetric hexagon of area 3. If 3ν²/4 > h, choose ρ < ν with 3ρ²/4 > h. The norm ball of radius ρ/2 has area greater than a fundamental cell of L. Projecting it into the cell produces two distinct points differing by a lattice vector of norm at most ρ. That contradicts the degree bound. Consequently 3ν² ≤ 4h and ν/h ≥ 9/40 forces h ≤ 26.

For each h, every eligible marked lattice has a unique basis of the form (a,0),(b,c) with ac=h and 0 ≤ b < a. The checker constructs 1+u+v on its ac cosets, rejects repeated support elements, and finds the kernel by binary elimination. For each qualifying lattice it supplies an explicit basis. A separate checker recomputes ν as the degree of the polynomial gcd of Xᵃ+1 and Xᵇ(1+X)ᶜ+1, then verifies independence, weights and zero syndrome of the supplied words. The wider recorded census through order 59 also covers the weaker local rate cutoff 3/20.

| h | ν | Marked lattices with ν/h ≥ 9/40 | Largest weight in the certified basis |
| ---: | ---: | ---: | ---: |
| 3 | 2 | 1 | 2 |
| 6 | 2 | 3 | 4 |
| 7 | 3 | 2 | 4 |
| 12 | 4 | 1 | 6 |
| 15 | 4 | 3 | 8 |
| 21 | 5 | 2 | 10 |

Section 1 settles the first four rows. Orders 15 and 21 are cyclic since H is abelian and both orders are square-free. Their remaining trinomials have representatives (0,1,4) and (0,1,5) in additive coordinates, under translation and multiplication by a unit. Translation of the polynomial only multiplies A by an invertible translation and preserves its kernel. Applying a unit relabels H, including the stabilizer embeddings below. The script tests every unit and every choice of initial term for the canonical representative.

## 4. A rank bound on the number of orbits

For these odd orders work over a splitting field of H in characteristic two. Extending the field preserves ranks. On each H-orbit every character occurs once. A is diagonal on the H-character spaces. Exactly ν characters are killed. Within each such space B is a t by t scalar matrix formed from three weighted permutation matrices, with every individual weight nonzero. The bipartite multigraph of those three matchings is connected because the identity matching identifies row and column labels and x,y generate the transitive action. The same reasoning works on U' for the inverse translations.

**Rank lemma.** The sum of three such matchings on t > 1 vertices per side has rank at least (t−1)/2. This includes cancellations between parallel edges.

To see this, remove zero entries and merge parallel edges into the matrix's ordinary support graph. A triple parallel edge would be an entire original connected component, impossible here. Every vertex has at least one nonzero singleton edge, so there are no isolated vertices. Consider a connected component of ordinary support with R rows, C columns and rank b. Start with one row, then repeatedly choose a row meeting both the columns already covered and a new column. Connectedness allows this until all columns have been reached. Each new row is linearly independent of the previously chosen rows and adds at most two columns. Therefore C ≤ 2b+1, improved to C ≤ 2b if there is a starting row of degree at most two. The same bounds hold for R after transposing.

If the ordinary support is connected, C = t already proves the lemma. If it is disconnected, every component touches an edge lost by cancellation because the original multigraph was connected. When both sides contain deficient vertices, the improved bounds give C+R ≤ 4b. If all rows have degree three, no column in that component can have degree two. Such a column would have a surviving double edge, whose incident row would also be deficient. Any deficient column therefore has degree one. There is at least one. Counting edges gives 3(C−R) equal to twice the number of degree-one columns, so C−R is positive and even. Consequently C+R ≤ 2C−2 ≤ 4b. Interchange rows and columns for the remaining case. Summing across components gives rank at least t/2 in this disconnected case.

Apply the rank lemma to each of the ν characters and to the transpose calculation. For even t, nullity per character is at most t/2. For odd t it is at most (t+1)/2. In order 15 the required fraction of the local kernel surviving B, averaged over both sectors, is at least (3/20)(15/4)=9/16. In order 21 it is at least (3/20)(21/5)=63/100. The only possible indices greater than one are therefore

    h=15: t=3,5,7
    h=21: t=3.

## 5. Check all remaining double cosets

J embeds in the cyclic H, hence is cyclic of order j dividing h. The nonabelian group K has order tj. The compatible orders across all four cases are 3, 5, 7, 9, 15, 21, 25, 35, 45, 63, 75 and 105. GAP's Small Groups Library supplies all groups at each order. This use of its classification is an external dependency. [Small Groups Library](https://gap-packages.github.io/smallgrp/)

For each nonabelian K and each cyclic subgroup J of the required order up to conjugacy, enumerate every injective homomorphism φ:J→H. Every orbit in Section 1 occurs as a quotient of H×K with the identification (z,sk) equivalent to (z+φ(s),k) for s in J. This follows by mapping (z,k) to z g k, with additive notation on H. In coordinates, a right translation sending coset representative w to s w' maps (z,w) to (z+φ(s),w'). Enumerate all unordered generating pairs of K; the order of the two terms of B does not affect B. Conjugating J only relabels K and the generating pairs. The test may include isomorphic cases repeatedly. Completeness uses coverage, not inequivalence.

Since h is odd and A is diagonalizable, its kernel has an invariant complement im A. Both are B-invariant. On im A the two-block chain complex is contractible because A is invertible; equivalently neither joint kernel contributes there. On ker A the rank calculation gives k = 2 dim ker(B|ker A). One can also obtain this by conjugating A to block diagonal form with zero and invertible blocks, then computing the two CSS ranks. The independent audit builds the full CSS matrices on the quotient and computes both ranks without this simplification.

| h | t | SmallGroup(order,id) | Embeddings and marked motifs tested | Generating pair tests | Largest k | Physical qubits |
| ---: | ---: | --- | ---: | ---: | ---: | ---: |
| 15 | 7 | (21,1) | 2 | 336 | 16 | 210 |
| 15 | 7 | (105,1) | 8 | 32,256 | 8 | 210 |
| 21 | 3 | (21,1) | 6 | 1,008 | 14 | 126 |
| 21 | 3 | (63,1) | 12 | 18,144 | 6 | 126 |
| 21 | 3 | (63,3) | 12 | 12,096 | 10 | 126 |

The other eligible orders supply no nonabelian group with the required cyclic stabilizer. None of the 63,840 tested cases reaches 3/20. The remaining candidate components of distance above six are exhausted, proving the theorem.

## 6. A code attaining six

The included 72-qubit instance uses SmallGroup(36,11). With indices starting at zero in the identity-first GAP ordering used by the generator, the left triple is (0,10,21) and the right triple is (0,1,14). The first pair of nonidentity elements commutes and the second pair does not. All checks have weight six. Both check matrices have rank 30. The catalog verifier certifies both X and Z distances exactly as six using meet-in-the-middle enumeration. This is an attainment witness for the mixed-support theorem. The same numerical parameters occur in earlier published codes, and we make no claim of inequivalence. The search log retains the tested candidates through the first witness.

## Reproduce

Run from this directory with Python 3.10 or later and GAP with the SmallGrp package. The reported runs used GAP 4.16.1 and SmallGrp 1.7.0. The wider normal-subgroup investigation in `extensions.py` and `check_critical.py` was an intermediate experiment; it is unnecessary for the final orbit argument.

```sh
gap -A -b -q small_groups.g > tables.json
python3 commuting_support.py
python3 double_cosets.py tables.json
python3 audit.py tables.json
```

The final two commands produce the histogram from restricted kernels and check it again using full CSS rows. The JSON files record each stabilizer embedding and its entire dimension histogram.

The following commands rebuild the attaining matrices in the same GAP ordering and invoke the upstream single-code verifier. Supply the path to a checkout of the Unsolved Science repository.

```sh
gap -A -b -q attainment-groups.g > attainment-tables.json
python3 attainment.py attainment-tables.json
python3 "$UNSOLVED_REPO/verifiers/phys-0001-qldpc/verify.py" attainment/mixed-36-11-10-21-1-14.json
```

## Related work

Lin and Pryadko introduced the 2BGA framework and gave subgroup and distance bounds. The earlier binomial argument eliminates a two-term block. PR #1970 addresses two abelian blocks in an abelian ambient group. PR #2070 examines many nonabelian groups through bounded sizes. The present result treats the mixed commuting and noncommuting trinomial supports at arbitrary group order. [Lin and Pryadko](https://arxiv.org/abs/2306.16400) · [Binomial case](https://github.com/Okidoki9903/unsolved-science/pull/561) · [Abelian classification submission](https://github.com/Okidoki9903/unsolved-science/pull/1970) · [Finite nonabelian screen](https://github.com/Okidoki9903/unsolved-science/pull/2070)

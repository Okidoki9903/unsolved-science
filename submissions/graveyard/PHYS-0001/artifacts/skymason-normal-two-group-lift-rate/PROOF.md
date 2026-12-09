# PHYS-0001: Rate obstruction for normal 2-group lifts of two zero-balance star families

## Scope

Work over F2. Let Q be S4 or A5, g=|Q|. The left regular 3×4 factor A has row i equal to I+L(a_i) in its private column and I in its common column, with all other blocks zero. The three projected marks are distinct, nonidentity and include at most one involution. The opposite 3×3 factor E is dense with one right-regular permutation per block. Every 2×2 rectangle is unbalanced: its ordered product of edge labels with alternating inverses is nonidentity. This condition and all restrictions are on the projected factors over Q. Use the native chain complex below, with 21g physical coordinates. This entry rules out only lifts of these projected factors over extensions G of Q by a finite normal 2-group K. It allows any conjugation action, split or nonsplit extension, and any lifts of the marks and dense labels consistent with the projection. It proves a rate exclusion, not a distance or noise threshold claim.

Write M=F2[Q] and view A,E as commuting maps of rectangular arrays with compatible left/right actions. The chain is
`M^(4×3) --d2--> M^(4×3) ⊕ M^(3×3) --d1--> M^(3×3)`,
where d2(z)=(Ez,Az) in array notation and d1(x,y)=Ax+Ey. In coordinates, E acts on the right-factor index with its displayed row/column orientation; A acts on the left index. Hence d1 d2=0 and k=21g-rank(d1)-rank(d2). The native row/column weights of both factors are at most 3, so each CSS check has weight ≤6. This is a regular lifted-product presentation as in Panteleev–Kalachev (arXiv:2012.04068, 2111.03654), not a two-block scalar code.

## Filtration of an extension

Choose representatives s(q) and write each g′=k s(q). The augmentation ideal J of F2[K] is nilpotent: for nontrivial K, pick a central involution z, quotient by it, and induct. Some power of J lies in (z+1), whose square is zero. On J^i/J^(i+1), factors from K act by identity by multiplication, and conjugation by K also acts by identity. Concretely, left multiplication by a lift carries fiber coefficients by conjugation and a kernel multiplier; right multiplication merely adds a kernel multiplier in these coordinates. Thus on each graded piece both chain maps preserve the induced Q action on the fiber: the left marks act by L(a_i) tensored with the induced representation, while right shifts act untwisted. Cocycle factors do not survive there. Refine further by a composition series of this fiber representation to use simple Q modules.

For a filtered linear map, the associated graded of its kernel embeds in the kernel of its induced graded map; equivalently the original rank is at least the sum of ranks of the graded blocks. Apply this to d1 and d2 separately. The total physical dimension is the sum of graded physical dimensions, so k upstairs is at most the sum of k values on the simple-twisted projected complexes, counted with multiplicity. In particular the lifted rate is at most the maximum of their rates. It is not necessary that an arbitrary lift have rate at most its own untwisted base code's rate.

## Complete list of twist modules

For S4, the normal Klein four group acts trivially on every simple binary module: any binary 2-group action on a nonzero vector space has a nonzero fixed vector (count vector orbits modulo 2), and the normal group's fixed space is invariant. On passing to S3, average over C3 to split the trivial C3 action from the sector with minimal polynomial x²+x+1. The former gives the trivial simple. In the latter, a transposition is Frobenius-semilinear on the resulting F4-vector space. It has a nonzero fixed vector (its binary action is an involution), whose F4-line is invariant; simplicity leaves the usual 2D binary module.

For A5, the projective action of SL2(F4) on five lines gives its exact even-permutation table. The accompanying certificate checks the algebra map from F2[A5] into F2 ⊕ M4(F2) ⊕ M2(F4) given by the trivial module, the deleted 5-point permutation module, and the natural F4 module. The image has rank 25, the dimension of the direct product algebra. Kernel powers have dimensions 35, 27, 17, 9, 0, so it is a nilpotent ideal and annihilates every simple module. Each matrix-algebra factor has just its defining simple module, of binary dimensions 1, 4 and 4 in this case. No external classification is needed for completeness.

## Finite rate certificates

Let d be the dimension of a twist module and t=dim ker E on the untwisted 3g-coordinate right-factor array. The two opposite modules in the twisted case are (ker E)⊗W and (coker E)⊗W, of dimension dt each. For any left module X, let h_X=dim coker(A:X^4→X^3). Pure bottom homology and top projection give an exact sequence with respective dimensions h_(ker E) and dim ker(A on coker E); hence k on the twisted complex is dt+h_(ker E⊗W)+h_(coker E⊗W). In the dual of a left module, let F_i be the mark's fixed space. Collapsing the private pivot images and then the common column gives h_X=Σ dim F_i−dim(F_1+F_2+F_3). In particular h_X≤2 dim X, so k≤5dt. The code calculates the fixed spaces exactly over F2 and may first use their pair-intersection upper bound to avoid computing terms that cannot exceed an achieved exact maximum.

In the untwisted regular module let h=dim coker A. Here h≤g/2: if the second smallest mark order is at least four, the largest single orbit-parity space leaves at most g/4+g/4; otherwise use two marks generating a subgroup of order M≥6 and leave a mark of order at least three. The common fixed space of the pair has dimension g/M. For orders 2 and 3 use this pair; when the two smallest orders are both 3, their cyclic subgroups either differ or the third distinct mark lies outside the common order-three subgroup. Applying the unswapped filtration also gives k≤4t+2h. Thus for A5, t≤32 implies k≤188, strictly below the required k≥189.

Normalize a dense partner at one pivot. Its remaining four labels run over all nonidentity quadruples; check the nine balance conditions. Row/column permutations and independent monomial gauges commute with A and are weight-preserving. If the pivot is (i,u), the normalized entry (j,v) is E[j,u]^-1 E[j,v] E[i,v]^-1 E[i,u], up to simultaneous conjugation. The exhaustive programs mark disjoint right gauge classes, without using transposition. The same operations commute with the left fiber representation in twisted cases. After one unit pivot, four binary difference entries in the residual give t by exact GF(2) rank.

| Base | Module | Enforced rate ceiling |
|---|---|---|
| S4 | trivial | 48/504, exact across 320 zero-balanced gauge classes |
| S4 | 2D natural | t≤15 gives ≤150/1008; larger t gives exact max 96/1008 |
| A5 | trivial | t≤32 gives ≤188/1260; larger t gives exact max 120/1260 |
| A5 | either 4D module | t≤37 gives ≤740/5040; larger t gives exact max 480/5040 |

S4 covers 223,652 normalized zero-balanced partners out of 279,841 quadruples; A5 covers 11,121,500 out of 12,117,361. Right-subgroup disconnection is allowed. For high-nullity twists, 30 S4 classes give 35,490 left-triple evaluations and 480 independently expanded controls; 19 A5 classes with two modules give 1,042,492 evaluated or rigorously bounded cases and 152 expanded controls. The programs check both maximizing examples and deterministic samples against fully expanded binary chain matrices.

Every number in the table is strictly below 3/20. By the filtration lemma, no extension in scope repairs the rate. A5's 188 and the low-nullity twisted ceilings are bounds, not claimed maxima. No other base templates, non-2-group kernel, distance guarantee or threshold claim is made.

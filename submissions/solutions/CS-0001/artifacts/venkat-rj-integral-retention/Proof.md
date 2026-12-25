# A sharp gap in converting the canonical 48-product scheme to integer arithmetic

Fix the 48 indexed rank-one terms of the published canonical 4×4 matrix multiplication algorithm. Let G be the 32 terms individually integral in the canonical coordinates, and H the remaining 16. Apply one common rational matrix-multiplication change of basis to all terms. A term counts as retained if its **entire tensor** then has integer entries.

**Theorem.** If even one retained term comes from H, at most **12** canonical terms can be retained. There is an explicit change of basis attaining 12, four of them from H. With no requirement to retain a term from H the maximum is 32. In particular, any integral algorithm retaining at least 13 canonical terms must retain them exclusively from G. An integral algorithm retaining 32 must retain exactly G.

The earlier certificate in PR #562 proves the unconditional maximum of 32. The result here identifies the unique maximizing index set and proves the sharp conditional maximum of 12. These results concern the specified decomposition, including rational changes of basis, per-term rescaling with product one, and factor-slot symmetries. They place no global lower bound on the integer rank of matrix multiplication. [Earlier obstruction](https://github.com/Okidoki9903/unsolved-science/pull/562) · [Canonical scheme, section 2.2](https://arxiv.org/abs/2609.12027)

## Why the contractions rule out coexisting terms

Write the three factors as Aᵢ, Bᵢ, Cᵢ with the output factor transposed. The common transformation sends them to P⁻¹AᵢQ, Q⁻¹BᵢR, R⁻¹CᵢP. For two or three **distinct** term labels, permute the B labels and the C labels independently to form blocks AᵢBⱼCₖ. Partition the blocks into directed cycles. Take the trace of each cycle product and multiply these traces together. Each block transforms by conjugation by P, preserving the scalar. Each original term contributes its A, B and C factors exactly once. Expanding the scalar therefore sums products of **entries of the original term tensors**. It is integral whenever all the indicated terms are integral, regardless of how their three rational factors were scaled.

Any nonintegral scalar excludes joint retention of those labels. The checker verifies 320 pair exclusions and 1,280 triple exclusions by exact integer arithmetic on doubled source matrices. It separately verifies the multiplication tensor on all 4,096 coefficients. Slot permutations and transpose are coordinate permutations and preserve entrywise integrality. They normalize the continuous change-of-basis group, so they cannot improve the retention bound.

## The finite upper bound and its witness

For each nonempty subset S of H, discard S if it already contains an excluded pair or triple. From G remove each vertex incompatible with one or two vertices of S. Join two remaining vertices if together with one member of S they form an excluded triple. The largest subset of remaining vertices with no edge is computed by branching on retaining or deleting one vertex. All members of G are already jointly integral in the original coordinates. Treating the verified exclusions only as necessary conditions makes the result an upper bound.

| Retained labels from H | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Certified upper bound on all retained labels | 11 | 10 | 11 | 12 | 5 | 6 | 7 | 8 |

Every subset of H with nine or more labels already contains a pair exclusion. The table entries below 12 are upper bounds. The attaining example is included in certificate.json as P, Q, R and their twice-inverses. Multiplying the transformed factors' integer contents checks divisibility of every transformed term tensor exactly. The 12 retained labels are 0, 4, 8, 23, 24, 25, 27, 28, 32, 34, 44 and 45 (zero-based). The four from H are 8, 24, 27 and 34.

This narrows the search for a 48-product integer algorithm. Any attempt that keeps 13 or more of these terms can restrict the fixed terms to G. Keeping all of G gives the existing 8×8×8 residual repair problem. Finding its 16-term integer decomposition remains open. [Published residual and existing 17-term repair](https://github.com/Okidoki9903/unsolved-science/tree/main/submissions/solutions/CS-0001/artifacts/aghilliotti-integral-rank48-residual-reduction)

## Reproduction

The reference matrices are pinned by commit and SHA-256. The checker needs Python 3.9 or later, its certificate, and these three files. It uses arbitrary-precision integers. The optional generator uses NumPy to search for contractions and a witness. All candidate inverses obtained numerically in generation must satisfy their exact inverse identities before use.

```sh
mkdir -p canonical
for mode in L R P
do
  file="4x4x4_48_canonical_${mode}.sms"
  curl -fsSL "https://raw.githubusercontent.com/jgdumas/plinopt/a539243938203fd1d2104a820930e8902df4aad7/data/$file" -o "canonical/$file"
done
python3 check.py canonical
python3 generate.py canonical regenerated.json
cmp regenerated.json certificate.json
```

The displayed upper bound follows solely from the contractions independently recomputed by check.py. Failure to discover another basis in a search would not prove it. [Source matrices](https://github.com/jgdumas/plinopt/tree/a539243938203fd1d2104a820930e8902df4aad7/data)

## A parameter-uniform obstruction in the Li–Wang–Hu family

A separate experiment targets the entire Li–Wang–Hu family D(t), whose nonzero parameter can change the decomposition’s orbit. In the authors’ one-based numbering, the following 16 **disjoint** pairs have trace tr(AᵢBᵢCᵢAⱼBⱼCⱼ) equal to 1/2 or −1/2 as a rational function of t.

    (1,32) (2,48) (3,40) (5,22) (6,35) (7,34) (8,28) (10,17)
    (11,25) (13,4) (14,44) (16,9) (21,38) (24,19) (26,12) (27,15)

Every nonzero rational specialization therefore requires changing at least 16 complete terms before obtaining an integral decomposition, even with a common rational change of basis. A repair that changes just 12 terms leaves at least four of these obstructing pairs intact. This also applies to the recently studied 12-term same-rank replacement, since only the retained terms enter the proof. The exact conditional maximum of 12 in the preceding sections is established for the pinned canonical scheme only. [Li, Wang and Hu](https://arxiv.org/abs/2607.15069) · [Agarwal’s local replacements](https://arxiv.org/abs/2609.13596)

The family checker reads the authors’ original notebook as data, confirms its digest, and computes the 16 trace identities symbolically with SymPy. It also checks that multiplying any factor entry by t gives a polynomial of degree at most two. Each coefficient of t³ times the residual of the full tensor identity thus has degree at most six. Seven distinct nonzero evaluations verify all 4,096 coefficient identities for the whole family by interpolation.

```sh
curl -fsSL 'https://raw.githubusercontent.com/Xinli-zjut/Substitution/d64bd592da4942fd68ef4456c07ee3fd744217c5/Section-5.2.1-DPS-numerical-tests-V%284%2C4%2C4%7C48%29/LRP_t.ipynb' -o LRP_t.ipynb
python3 family.py LRP_t.ipynb
```

The reported result was also cross-checked using the symbolic matrices deposited with the [local-rank paper](https://doi.org/10.5281/zenodo.22684265).

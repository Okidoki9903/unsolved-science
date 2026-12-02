# Spacing the regular partitions

For n=12L+T, use the original 12-triangle partitions A and B and the cap of size T. Fix an order on the L rulers. For each selected integer k, assign A to the first k rulers and B to the others. For **T in {10,11,12,13,14,15,16,18,19}**, all five branch shapes can be covered by selecting the even integers in [0,L] together with L. This gives **1+ceil(L/2) partitions**, for every L≥5. It improves the original L+1 bound in nine of the twelve residue classes. The same five-shape Rosa labeling has the chosen hub at zero and every positive vertex label in its exact edge-difference set.

The result applies to every connected triangular cactus with a hub whose deletion leaves components of at most six vertices. Write (b,s,d,p,c) for the counts of bare, single, split, stack, and chain branches at the hub. Their triangle weights are 1,2,3,3,3. [Five-branch construction](../README.md)

## Pair removal

The two certified regular partitions together realize 63 profiles of weight 12. Every profile of weight at least 26 contains one of them. The checker enumerates weights 26 through 48. Above 48 one of the five homogeneous regular groups must fit. Otherwise b≤11, s≤5 and d,p,c≤3 would give weight at most 48.

At weight at least 50 remove three disjoint regular profiles in succession. After removing two the weight is still at least 26. At least two of the three groups can use the same partition. Keep that pair and return the third group to the remainder. Removing the pair uses an even number of A rulers.

If L is even, repeat until two rulers and the cap remain. When four or more rulers remain, the weight is at least 48+T≥53. The terminal weight is T+24. An ordinary terminal placement uses two A rulers or two B rulers and a disjoint cap. Joint placements can use the marks of the cap and one or both of these rulers, keeping the same difference triples on each ruler and on the cap.

If L is odd and the original profile contains any ordinary B regular profile, remove it and use the even argument. If no B regular profile fits, the original L+1 construction uses A on every ordinary ruler. Its possible exceptional joint uses at most one other ruler. Its total A count is consequently L or L−1, both selected. As in the original construction, L and the chosen rulers stay fixed throughout. Removing a group refers to allocating branches among these existing rulers.

## Terminal checks

| T | Weight | Profiles checked | New placements | Uncovered |
|---:|---:|---:|---:|---:|
| 5 | 29 | 1,135 | 22 | 2 |
| 8 | 32 | 1,582 | 28 | 2 |
| 9 | 33 | 1,785 | 12 | 1 |
| 10 | 34 | 1,946 | 25 | 0 |
| 11 | 35 | 2,149 | 24 | 0 |
| 12 | 36 | 2,401 | 12 | 0 |
| 13 | 37 | 2,604 | 24 | 0 |
| 14 | 38 | 2,856 | 21 | 0 |
| 15 | 39 | 3,164 | 8 | 0 |
| 16 | 40 | 3,416 | 19 | 0 |
| 18 | 42 | 4,096 | 3 | 0 |
| 19 | 43 | 4,404 | 9 | 0 |

The five profiles still uncovered by the terminal menus are (0,1,4,5,0) and (0,1,5,4,0) at T=5, (0,1,4,6,0) and (0,1,5,5,0) at T=8, and (0,0,5,6,0) at T=9. For these three residue classes L+1 is also necessary with the augmented records, as shown below. For T=5 and 8 the half-sized list already covers all mixtures consisting of splits, stacks and exactly two bare branches. There the terminal failures contain a single branch of weight two. A subprofile of the specified mixture contains no such branch.

## Sharpness for the nine complete residues

Take r=T mod 3 bare branches together with only split and stack branches. Every disjoint regular ruler has four splits on A or four stacks on B. Indeed any bare branches must be in the cap or its joint placement because r≤2. The checker independently enumerates every doubled-branch packing on either fixed regular partition.

With j rulers of type A write the split count as 4j+e. For an ordinary cap its offsets e range from zero to D=floor(T/3). For a joint record on one or two A rulers, let a denote their number and subtract 4a from its split count to obtain e. For a B joint, e is its split count. The table gives the full sets from the archived records, allowing endpoints only when the requisite rulers exist.

| T | Possible offsets, inclusive |
|:---|:---|
| 10,11,12,13,14,16 | −2 through 5 |
| 15 | −1 through 6 |
| 18,19 | 0 through 7 |

These sets each have eight consecutive integers. A gap of at least three between selected indices thus leaves at least one split count uncovered. For each listed T, the smallest offset exceeds −4, and the largest is less than D+4. Consequently zero splits force j=0, and the maximum of 4L+D forces j=L. The selected indices must include both endpoints with each gap at most two. At least 1+ceil(L/2) are necessary.

## Why three residues still require every index

For T=5 and 8 take precisely one single branch and otherwise only splits and stacks. For T=9 use only splits and stacks. The lone single cannot occur in a disjoint regular ruler, since 12−2 is not divisible by three. From the complete joint menu, the possible offsets for these profiles are −2 through 3 at T=5,8 and −2 through 4 at T=9. The ordinary cap realizes offset one in each case. In every set one is the only element congruent to one modulo four. For each k=0,…,L take 4k+1 splits and fill the remaining weight with stacks and the stated single. An allocation using j A rulers must have 4j+e=4k+1. This forces e=1 and j=k. Every possible A count is necessary, and the original construction supplies all L+1 choices.

This exact minimum concerns the original two regular partitions, arbitrary disjoint local placements, the original terminal records, and the additional joint records in this package. Different joint placements or different mark systems could change the optimum. With the original records alone, L+1 is sharp in all twelve residue classes. The included original-spacing checker verifies its forcing offsets. For a general disjoint cap holding D doubled branches in every mixture, the exact admissible index step is floor((D+1)/4), since successive intervals [4j,4j+D] must meet or be adjacent.

## Replay

Place this directory under the original five-branch release and run `python -I -B check.py`, or pass `--base-dir` with the directory containing its `check.py` and `placements.json.gz`. Python's standard library suffices. The verifier checks all 207 new records by recovering branch incidence and comparing every symbolic edge difference with the prescribed partition. For every record it also reconstructs a full graph on five explicit rulers and checks its labels, exact edge-difference set and every triangle triple. It then enumerates all terminal profiles and reports any uncovered ones. [Verifier](check.py) · [Joint records](extensions.json.gz) · [Replay](replay.json)

The earlier four records for cap 18 are retained in [the original uncompressed archive](extensions.json); the current replay uses the expanded compressed archive linked above.

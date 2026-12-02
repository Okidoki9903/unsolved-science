# Half as many partitions for an 18-triangle end cap

Let n=12L+18 with L≥5. Every cactus whose branches at a chosen hub have at most three triangles has the five-branch Rosa labeling using one of **1+ceil(L/2)** fixed difference partitions. In the ordered list of L rulers, assign A to the first k rulers and B to the others. Take k=0,2,4,… up to L and include L itself if it is odd. For example, n=78 has L=5 and uses k=0,2,4,5. The hub receives zero, all positive vertex labels belong to the edge-difference set, and each edge difference occurs exactly once. For these orders the set is 1 through 3n−1 together with 3n+1.

This result covers every mixture of bare, single, split, stack, and chain branches. Equivalently, deleting the hub leaves components of at most six vertices. The fixed folds and the cap of size 18 are those in the five-branch construction. A and B are its two regular partitions. The four extra joint placements below allow a ruler and the cap to share vertex marks while preserving their original difference triples. The construction uses the existence of four-mark rulers with defect three at every L≥5. [Liu et al., Theorem 1.6](https://arxiv.org/html/2510.20446v1#Thmtheorem1.6)

## Even numbers of rulers

For every profile of weight at least 26, some group of weight 12 from the union of A and B fits inside it. For weights 26 through 48 the checker verifies this by enumerating every profile. At weight 49 or more, the five homogeneous regular groups suffice. Without one, at most 11 bare branches, 5 singles, and 3 of each three-triangle type could occur, with total weight at most 48.

At weight at least 50, choose three disjoint regular groups in succession. After removing two, at least 26 triangles remain for the third choice. At least two of the groups can use the same partition, A or B. Remove these two and return the third to the remaining profile. This fills two rulers and uses an even number of A rulers.

When an even number of rulers remains, apply the pair removal until exactly two remain. With four or more rulers left the weight is at least 18+4·12=66, above 50. For two rulers the weight is 42. Of the 4,096 possible profiles, all but six have an ordinary allocation using AA or BB and the cap. The other six use an ordinary ruler and a joint placement on a second ruler of the same type and the cap. The four new joint records contain ten three-triangle branches each. Here are their split, stack, and chain counts.

| Joint ruler | Splits | Stacks | Chains |
|:---|---:|---:|---:|
| A | 3 | 7 | 0 |
| B | 7 | 3 | 0 |
| B | 6 | 3 | 1 |
| B | 7 | 2 | 1 |

The checker enumerates the two ordinary allocations and these joint alternatives and verifies that their union gives every profile of weight 42. All A counts used in this construction are even. The argument removes profiles of branches. All coefficient identities use the parameter m=6L of the original full ruler system, including during the last step.

## Odd numbers of rulers

If a B regular profile fits, reserve it and apply the even argument to the other L−1 rulers. The total A count is even. If none fits, use the original construction for T=18. Its terminal weight of 30 always decomposes into one ordinary regular group and the cap. Every regular group in such an allocation must use A, since the whole profile contains no B regular profile. This gives the additional choice k=L.

## Optimality in the augmented scheme

Consider graphs consisting entirely of split and stack branches, with d splits and 4L+6−d stacks. On a disjoint regular ruler every such placement has four splits on A or four stacks on B. The included checker enumerates all placements on each of the two formal partitions. In a disjoint cap the number of splits ranges from zero to six.

For j rulers of type A, a disjoint allocation therefore has 4j through 4j+6 splits. The A joint adds 4j−1 for j>0. The B joint with no chains adds 4j+7 for j<L. The joint placements with a chain cannot appear on these graphs. The counts 0 and 4L+6 force the endpoints j=0,L. A gap of three or more between consecutive selected indices leaves at least one split count uncovered, since the maximum offset to the left is seven and the minimum offset to the right is minus one. Thus at least 1+ceil(L/2) distinct indices are necessary. The upper bound attains this count for all five shapes.

The optimality claim allows arbitrary disjoint regular and cap placements on the specified marks and the four specified joint placements. Additional joint placements or other mark systems require a separate lower bound. With only the original positive archive, L+1 is necessary at all twelve cap sizes. The proof and general disjoint-cap spacing formula are in `original.md`.

## Verification

Run `python -I -B check.py` in this directory. The standard-library verifier replays the underlying large-order certificate and the twelve original lower bounds. It checks the new coefficient identities and incidences, reconstructs a full 78-triangle labeled graph for each new record, and verifies every terminal profile. The original ruler construction is described in the [parent proof](../README.md). [Checker](check.py) · [New placements](extensions.json) · [Recorded results](replay.json)

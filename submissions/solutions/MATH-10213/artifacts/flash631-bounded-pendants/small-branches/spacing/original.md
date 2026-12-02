# How many of the two-ruler partitions are necessary?

Fix the two regular partitions A and B from the five-branch construction. Fix its original cap for the chosen order and the 49 joint placements in its certificate archive. For n = 12L+T with L ≥ 5, the exact minimum number of its global partitions needed to cover all five-shape profiles is **L+1**. This holds for each of the twelve cap sizes. The necessity already follows from a family using split and stack branches and at most two bare branches.

The necessity applies even if one searches for fresh placements inside any disjoint regular group or the ordinary cap. When a ruler and the cap are used jointly, the theorem allows the 49 archived joint placements. Additional joint placements could admit other split counts.

## A profile forcing each number of A rulers

Write T = 3D+r with 0 ≤ r ≤ 2. For each k = 0,…,L take exactly r bare branches, d = 4k+h split branches, and 4L+D−d stack branches, where h = min(3,D). This gives r+3(4L+D) = n triangles, and both counts are nonnegative even at the endpoints.

Consider a placement using j rulers of type A, where j counts the joint ruler also, if there is one. All bare branches lie in the cap or the joint group. Indeed, each other ruler carries a multiple of three triangles, and the total number of bare branches is less than three. Thus every ordinary ruler has four doubled branches, all of them splits on A and all of them stacks on B. The checker verifies this rigidity even for placements outside the saved regular menus. It enumerates triples of formal marks carrying the prescribed differences, builds every split and stack branch, and covers the twelve triangle slots with four branches whose nonzero vertex marks are disjoint.

With a disjoint cap the possible split counts are precisely 4j+e for 0 ≤ e ≤ D. The cap provides every such e. If a joint placement on A contains x split branches, its offset relative to 4j is e=x−4. On B it is e=x. Filtering the joint archive for exactly r bare branches and zero singles and chains yields the complete table below. The two extra entries for T=5 and the one for T=8 use B, so they require j<L.

| T | D | Extra offsets from the joint archive | Forcing offset h |
|---:|---:|:---|---:|
| 5 | 1 | 2, 3 | 1 |
| 8 | 2 | 3 | 2 |
| 9, 10, 11 | 3 | None | 3 |
| 12, 13, 14 | 4 | None | 3 |
| 15, 16 | 5 | None | 3 |
| 18, 19 | 6 | None | 3 |

In every row h is the only possible offset congruent to h modulo four. A placement of the chosen profile must satisfy 4k+h=4j+e. It follows that e=h and j=k. This supplies one necessary partition for each k. The existing upper bound assigns A to the first k rulers and B to the rest, so these L+1 partitions suffice. The argument applies to any ordering of A and B because it uses only their counts. [Five-branch construction](../README.md)

## The exact spacing formula for a larger disjoint cap

The same interval argument gives a conditional design rule for a cap of any size. Suppose a cap of size 3D+r has a single partition carrying every mixture of D doubled branches and r bare ones. Keep all regular groups disjoint from the cap. The attainable split counts at j are exactly the integer interval [4j,4j+D]. For L ≥ 1, a list covering every integer from zero to 4L+D must contain j=0 and j=L. Two consecutive chosen indices separated by a gap g leave no missing integer precisely when 4g ≤ D+1.

Put q = floor((D+1)/4). For q ≥ 1 the exact minimum is 1+ceil(L/q). At least ceil(L/q) index gaps are required because they sum to L. Choosing indices 0,q,2q,… and finishing at L attains the bound. If q=0, disjoint placements alone miss some split counts even when every index is used. In particular, spacing the indices two apart requires D ≥ 7, or a cap with at least 21 triangles. This is a conditional statement about a common cap partition carrying the specified mixtures. A concrete larger cap with that coverage is an additional construction requirement.

## Replaying the result

Run `python -I -B original_spacing.py ../placements.json.gz` in this directory. To replay elsewhere use `python -I -B original_spacing.py path/to/placements.json.gz`. It checks the archive's SHA-256 digest, enumerates the regular packings, extracts all relevant cap and joint profiles, and verifies the unique-offset test modulo four. Its arithmetic applies to every L without a finite cutoff. [Checker](original_spacing.py)

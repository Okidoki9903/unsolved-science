# How far must a Ramsey coloring of K₄₃ depart from cyclic symmetry?

**Every red/blue coloring within 21 individual edge changes of any cyclic coloring of K₄₃ contains a monochromatic K₅.** A hypothetical coloring that would raise the lower bound for R(5,5) to 44 must therefore differ on at least 22 edges from every cyclic coloring, in every labeling of the vertices. Whether such a coloring exists, and whether 22 changes would suffice, remain open here.

For a fixed cyclic ordering, a color is assigned to each of the 21 possible circular edge lengths. This gives 2,097,152 labeled centers. Distinct centers differ on at least 43 edges, so their radius-21 neighborhoods are disjoint. The result excludes exactly 2²¹ × Σₖ₌₀²¹ binom(903,k), or about 3.90 × 10⁴⁸, distinct labeled colorings in that ordering. Colorings from different vertex orderings may overlap.

## Exhaustive argument

1. **Count how many translates a single edit can hit.** Take any monochromatic five-set in a cyclic coloring. Its 43 translates are distinct because 43 is prime. If a length occurs on *m* edges of the five-set, a fixed edge of that length belongs to exactly *m* translates. Thus if the largest length multiplicity in the set is *M*, at least ceil(43/*M*) edits of its original color are needed to hit the orbit. Maximize this bound over the five-sets of each color separately, then add the two bounds. The two sets of edited edges are disjoint.
2. **Classify the remaining centers.** The count gives at least 22 for 2,097,068 centers. The other 84 split into two classes of 42 under multiplication modulo 43 and color exchange. Representatives have red-length bit masks 1,751,619 (Exoo's center) and 6,122, with bit *d*−1 representing length *d*. Their initial monochromatic five-clique counts are 43 and 387.
3. **Branch on individual edge edits in both colors.** For every five-set with at least eight of its ten edges initially the same color, record an implication. If all edges initially in the minority are edited, at least one of the majority edges must also be edited. A fully monochromatic five-set gives an unconditional obligation. These necessary conditions suffice for the exclusion even though five-sets with a larger minority are omitted.
4. **Exhaust all possibilities through radius 21.** At an active obligation, branch over each available candidate edge, forbidding earlier choices in later branches. Empty obligations and families of pairwise disjoint obligations larger than the remaining edit budget close a branch. An initial monochromatic five-set must contain an edit. Translation permits the first such edge of length *d* to be placed at {0,*d*}. Both representative searches exhaust their branches with zero feasible assignments to the relaxed conditions.

## Replay

Run these commands from the repository root. The C++17 checker enumerates all 962,598 labeled five-sets, propagates length-mask bounds by direct enumeration of supersets, and reruns the two exceptional searches. It prints `PASS` after closing both trees, with 75,086 nodes for mask 6,122 and 1,634,438 for Exoo's mask.

```sh
bundle=submissions/graveyard/MATH-10081/artifacts/nixhound-cyclic-21-edge-exclusion
g++ -std=c++17 -O3 -march=native -Wall -Wextra -pedantic "$bundle/check.cpp" -o /tmp/ramsey43-check
/tmp/ramsey43-check
```

The Python 3.10+ implementation uses the standard library. It enumerates five-sets through vertex zero, computes a maximum over subsets, and uses integer bit masks with a different branch and packing order. It also checks a published 18-edit near miss against all five-sets and recovers its two red five-cliques. This replay takes several minutes on a single core. A successful comparison produces no output.

```sh
bundle=submissions/graveyard/MATH-10081/artifacts/nixhound-cyclic-21-edge-exclusion
python3 "$bundle/investigate.py" > /tmp/ramsey43-result.json
diff -u "$bundle/results.json" /tmp/ramsey43-result.json
```

## Current bounds and prior work

The catalog asks for a coloring of K₄₃ with zero monochromatic five-cliques. Exoo constructed one on 42 vertices. Angeltveit and McKay established the upper bound of 46. This investigation gives a local obstruction inside the published interval 43 ≤ R(5,5) ≤ 46. [Exoo 1989](https://doi.org/10.1002/jgt.3190130113) · [Angeltveit and McKay](https://arxiv.org/abs/2409.15709)

Prior work excludes exactly cyclic K₄₃ colorings. Ge and coauthors studied edits to Exoo's cyclic center. A subsequent public computation classifies its best red-deletion near misses and allows one or two initially blue edges to change in the reverse direction. Other work checks local neighborhoods of particular near misses. Here both directions of recoloring are allowed at every cyclic center, subject to a total of 21 edits. Priority for this particular radius has not been established. [Circulant Ramsey search](https://fabiofurini.github.io/ramsey-number-lower-bounds/known-numbers.html) · [Ge et al.](https://arxiv.org/abs/2212.12630) · [Exoo deletion study and near-miss control](https://rstation.ai/problems/ramsey_5_5/papers/17) · [Earlier census and local searches](https://github.com/wustep/maths/tree/main/problems/ramsey-r55/compute)

# Prescribed boundaries on rings of claws

## Question and result

[Ulyanov's Problem 7.1](https://arxiv.org/pdf/2511.02892#page=8) asks whether every bicritical snark is almost connected over each abelian group of order four. The workshop paper reports tests on the Petersen graph and both Blanuša snarks. Here a reduction to four consecutive claws answers the question for **every Isaacs flower snark**. The same calculation classifies the allowed boundaries on a larger family, including graphs that are 3-edge-colourable.

Use $A=\mathbb Z_2^2$ or $\mathbb Z_4$. Orient edges and assign each edge a nonzero element of $A$. A boundary is the sum of outgoing labels minus the sum of incoming labels at each vertex. Reversing an edge and negating its label preserves all boundaries. Only prescriptions of total zero can occur. The term *almost* means that among total-zero prescriptions the only impossible one is the identically zero prescription.

Take $n\ge3$ copies of the claw $K_{1,3}$. Give each claw's three leaves indices $0,1,2$. Join like-indexed leaves in consecutive claws and join final leaf $i$ to initial leaf $\pi(i)$ for any permutation $\pi$. Independent permutations between consecutive claws give the same class by renumbering the leaves. We call the last matching the seam.

**Theorem.** For either group the impossible total-zero prescriptions are exactly those in this table.

| Size and seam | Impossible prescriptions |
| --- | --- |
| $n\ge5$ odd, $\pi$ a transposition | Only the identically zero prescription |
| $n=3$, $\pi$ a transposition | Exactly the 16 prescriptions supported on the triangle of the fixed strand, including zero |
| All other cases with $n\ge3$ | None |

When $n$ is odd and the permutation exchanges two leaves, this is the standard flower graph $J_n$. The result for $n\ge5$ gives an infinite bicritical family by the classification cited below. A transposition means a swap of two indices with the third fixed.

## Method

### A relation at each claw

Direct the three strands forward and point the spokes toward the claw center. Put $X=(A\setminus\{0\})^3$ and $X_s=\{x\in X:\sum_i x_i=s\}$. A letter $b=(b_c,b_0,b_1,b_2)$ records the four requested vertex boundaries, with total $h(b)$. For incoming triple $x\in X_s$ and outgoing triple $y$ the spoke at leaf $i$ must be $x_i+b_i-y_i$. Thus a transition $xR_by$ is possible exactly when
$$
y\in X_{s+h(b)}, \qquad y_i\ne x_i+b_i\quad(0\le i<3).
$$
The sum condition gives the center equation, since the center receives all three spokes. Every path in the successive relations provides actual edge labels, with no zero label. To close the ring the final triple must be $\tau x$ where $(\tau x)_i=x_{\pi(i)}$ and $x$ was the initial triple.

We may start at a claw with nonzero letter whenever the prescription is nonzero. If the old word is $uv$ and $v$ begins there, the new word is $v\,\rho(u)$ where $\rho$ fixes the center coordinate and sends leaf coordinates to $(b_{\pi(i)})_i$. Indeed $xR_by$ is equivalent to $(\tau x)R_{\rho(b)}(\tau y)$. A path through the rotated word from $x$ through $z$ to $\tau x$ gives a path through $u$ from $\tau^{-1}z$ to $x$, followed by $v$ from $x$ to $z$. The total is unchanged.

### Two finite tests

1. For each letter and each starting sum, **any two distinct output states together have at least two predecessors** in the starting class. Either output may supply both predecessors.
2. For every word of four letters whose first letter is nonzero, some starting class contains two distinct inputs whose rows in the product relation have **all but at most one output in common** in the corresponding ending class.

Here and below the product follows the letters in reading order. The tests hold for both groups, with the finite computations described in the next section.

The first property extends to any suffix by induction backwards. Pull a pair of outputs back one step, keep two distinct predecessors, and repeat. For an empty suffix use the pair itself. The second property persists when the prefix is lengthened. Take any two distinct outputs after the added suffix. Two distinct states at the earlier cut reach one or the other of those outputs. At least one such state belongs to both prefix rows, so at least one of the two outputs belongs to both lengthened rows. Thus the complement of their common outputs still has size at most one.

Now start with a nonzero letter and take the first four letters. Keep the two inputs $x,x'$ from test 2. Because the entire sum is zero, $\tau x,\tau x'$ lie in the correct final class. Pull this pair backwards through the remaining suffix. At least two distinct states at the cut reach one or the other of these terminal states. At least one belongs to both prefix rows. If its suffix ends at $\tau x$, choose the prefix starting at $x$. Otherwise choose the prefix starting at $x'$. This is a closed labeling for any $n\ge4$ and any seam. The argument also applies to longer chains even if the only nonzero letter occurs just before the original seam.

### Finite verification

[The main checker](pairs.py) uses a bit for each possible output in a given class. It enumerates all $256$ letters on each of the four starting classes. One class has six states and three have seven. Each letter shifts these four classes by a permutation, giving $256(\binom62+3\binom72)=19{,}968$ checks of test 1.

For test 2 begin with the identity relation. Allow all 255 nonzero letters first and all 256 letters afterwards. A row of a product is the union of the new rows indexed by the old row. Discard a product once two rows have the required intersection. This is valid by persistence. Among the rest merge only identical products with the same accumulated sum. The table counts the distinct products remaining.

| Group | One claw | Two | Three | Four |
| --- | ---: | ---: | ---: | ---: |
| $\mathbb Z_2^2$ | 255 | 1,614 | 72 | 0 |
| $\mathbb Z_4$ | 255 | 1,076 | 42 | 0 |

An empty last column proves test 2 for all $255\cdot256^3$ words. No random sample is used in this deduction.

[The second checker](literal.py) builds the local tables independently. It enumerates $3^9=19{,}683$ assignments of incoming, outgoing and spoke labels per group and computes the four boundaries by incidence. It checks the reversal $R_{-b}=R_b^{-1}$ and the two-state image property, equivalent to test 1 by reversal. It composes ordinary sets and obtains the same table. The additional random checks of seam rotation are regression tests only.

### Three claws

After the third step in the main checker, retain all words for each unpruned product. For each of the six permutations and each surviving product of total zero, check whether a row $x$ contains $\tau x$. An earlier discarded prefix already closes by the pair argument, including when the remaining suffix is empty. The checker compares the **set of failing words** against the explicit set of total-zero words with nonzero first letter supported on the fixed strand of a transposition, and the empty set for other permutations. There are $3\cdot4=12$ such words per transposition in the chosen starting position. Rotation gives every nonzero assignment of sum zero on that triangle. Including zero there are $4^2=16$ in total.

### The zero boundary

First use $\mathbb Z_2^2$. The sum of strand labels stays fixed. At sum zero the triple lists the three nonzero elements in some order. A step must change every coordinate, hence applies a three-cycle. Any even permutation is obtainable for $n\ge2$, since two factors already give all three elements of the alternating group and further multiplication preserves that set. An odd permutation is impossible in this class.

For a nonzero sum $s$, the only patterns are $(s,s,s)$ and permutations of $(s,a,a)$ with $a\ne s$. The first pattern has no adjacent state, because every state has an $s$ somewhere. In the second pattern consecutive positions of the singleton $s$ must differ. The repeated colour must change as well, since two subsets of size two in three positions intersect. Conversely these changes suffice. There are exactly two choices of repeated colour, so closure requires $n$ even. For even $n\ge2$ the singleton can reach its prescribed final position, since in two steps on three positions with no immediate repeat one can reach any position. This proves the zero-boundary classification in the first group.

For either group and any fixed subset of allowed edges $D$, the number of zero-boundary labelings allowing zeros on $D$ and forcing zero outside $D$ is $4^{|D|-|V|+c(D)}$, where $c(D)$ counts components including isolated vertices. Choose values freely off a spanning forest of $(V,D)$ within $D$ and determine the forest edges by removing leaves. The root equation holds by cancellation. Inclusion-exclusion over forced zero edges now shows that the number of nowhere-zero labelings is the same for both groups.

## Reproduction

From the repository root run the following commands with Python 3.10 or later and the pinned Lean release.

```console
python -I -X utf8 -B submissions/solutions/ARXM-30137/artifacts/flash631-flower-pairs/pairs.py
python -I -X utf8 -B submissions/solutions/ARXM-30137/artifacts/flash631-flower-pairs/literal.py
python -I -X utf8 -B tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/ARXM-30137/artifacts/flash631-flower-pairs/Pair.lean
```

The first two commands reproduce [pairs-replay.json](pairs-replay.json) and [literal-replay.json](literal-replay.json). [Pair.lean](Pair.lean) proves the reduction from the two finite tests to closure at arbitrary length. Its abstract inputs are transition relations, the sum classes and their shifts, and a compatible seam. The two finite tests are explicit hypotheses in Lean and are checked separately by the programs. The identification with graph labeling, the three-claw exception and the zero-boundary calculation above are written arguments with the indicated finite checks.

## Scope and references

This proves the prescribed-boundary assertion for flower snarks. The general claim for all bicritical snarks remains open in this work.

- [Open problems of the 33rd Workshop on Cycles and Colourings, Section 7](https://arxiv.org/pdf/2511.02892#page=8) gives the question, definitions, earlier tests and the observation about the Tietze graph.
- [Mazák, Rajník and Škoviera, *Morphology of small snarks*, p. 27](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v29i4p30/pdf/#page=27) records bicriticality for odd orders of the claw ring starting at five, including the 20-vertex case.

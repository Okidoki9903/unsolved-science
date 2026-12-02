# Preserving one triangle-difference partition

The three edge differences of a triangle form an unordered triple. A family has a common partition if its vertices can be labeled so that every graph gives the same collection of triples. A Skolem table supplies one possible input partition. The resulting partition can have a different form.

Suppose all candidate seed cacti have the same ordinary edge count and the same triangle-difference partition. At each root use the extreme label prescribed by the ordinary or strict construction. Suppose the possible caps also share one partition. The four-mark ruler construction gives **one output partition for all choices of seed graphs and caps**. Each ruler may carry an unrelated seed. This stronger statement assigns columns locally along the triangle incidence tree. The general Lean theorems in the main note prove the labeling properties for a fixed coloring. The following additional argument proves uniformity of the triangle partition.

## Assigning the columns

Write the old triple as \(a,b,a+b\), with \(0<a<b\). The old edge differences are distinct. Order the three vertices as \(u,v,w\) so that \(uv\) has difference \(a\) and \(vw\) has difference \(b\). The label changes along this path have a common sign \(s\). Let \(X_0,X_1,X_2,X_3\) be the ruler marks. Three slots numbered 0, 1 and 2 refer to \(u,v,w\). If this triangle contains the common root, let \(d\) be its slot. Otherwise put \(d=3\).

For an even permutation \(\sigma\) of the four positions, give slot \(j\) the digit

\[
s\bigl(X_{\sigma(j)}-X_{\sigma(d)}\bigr).
\]

The common root receives zero. At any other slot the twelve digits run through the entire signed ruler support exactly once. The twelve even permutations send any ordered pair of distinct positions to the twelve ordered distinct pairs. Negation permutes the signed support.

Traverse the triangles outward from the root in the incidence tree. At each triangle containing the root, assign the twelve permutations bijectively to the twelve copies. At each later triangle, the parent vertex already has its twelve digits. Assign each copy the unique permutation giving that parent its previously assigned digit. This uses every permutation once. Each new vertex receives the whole support across its copies. The new triangle meets the part already labeled only at its parent. The same rule works on several branches at one articulation vertex.

## The resulting triples

Use the scaling and cap placement of the main theorem. Vertex labels are distinct. Different layers use disjoint digit supports, each vertex in one layer uses every digit once, and different old labels occupy separate integer cells or residue classes. The three positive lengths in the copy carrying \(\sigma\) are

\[
ka+X_{\sigma(1)}-X_{\sigma(0)},\quad
kb+X_{\sigma(2)}-X_{\sigma(1)},\quad
k(a+b)+X_{\sigma(2)}-X_{\sigma(0)}.
\]

Here \(k\) exceeds the largest ruler difference. The old sign and the normalizing slot have canceled. These twelve triples depend only on the old triple and the ruler. The singleton layer gives the old triples multiplied by \(k\). The cap contributes its own partition. The argument applies to ordinary and hooked ruler supports. It also works with ordinary bands rooted at zero before adding the low and high root triangles of the every-order construction.

## One partition at order 1,568

At order 16, a search using the [single Skolem table](skolem16.txt) produced 807,181 distinct shapes for which an extreme vertex belongs to one triangle. Each counted witness was checked against the table. The first bounded search left nine records without witnesses. None of those nine contributed to this bound. Reflection puts the maximum at the chosen degree-two vertex without changing any triangle difference. [Count and input hashes](fixed-seed-count.json) · [Counting code](count_fixed.py) · [Order-16 census](https://github.com/Okidoki9903/unsolved-science/pull/3946)

Choose eight ordinary rulers. Use one rooted shape for each twelve-copy layer, one for the singleton, and one for the cap. All these inputs have 16 triangles. By the centroid argument in the main note, at least

\[
\binom{807181+7}{8}\binom{807181+1}{2}
=1456043634816846293265268822187184267247121688380763462
\]

pairwise nonisomorphic 1,568-triangle cacti have **the same partition**. Root-branch multiplicities distinguish the graphs. The preceding construction supplies their common partition.

Running `python patterns.py` builds two different ordinary bouquets from disjoint seed selections and compares their full partitions. It repeats the comparison for strict bouquets at order 986. To reproduce the seed count, run `python count_fixed.py <finite-census-artifact> <order16-graphs.bin> <new-directory>` with the graph file produced by the order-16 replay in PR #3946. [Seed inputs](fixed-seeds.json) · [Comparison receipts](pattern-replay.json)

Earlier local triangle trades preserved every triangle's differences for related families. Here the entire rooted seed can vary independently from one ruler layer to the next. The local assignment explains why these replacements preserve a single output partition. [Earlier local trades](https://github.com/Okidoki9903/unsolved-science/pull/3783)

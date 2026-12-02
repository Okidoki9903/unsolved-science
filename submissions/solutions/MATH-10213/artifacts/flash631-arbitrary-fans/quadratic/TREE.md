# Exact allocation among two sets of marked vertices

Let `p≥1` vertices be of low type and `q≥1` vertices of high type, with `k=p+q`. Suppose the construction supplies one group of `M≥1` triangles and `(g−1)/2` groups of `C=2M` triangles, for odd `g`. Each group can be split in *every* integer proportion between *any* one low and one high vertex, independently of the other groups. This includes assigning every triangle in a group to the same vertex. The required additional counts at the vertices are nonnegative integers `w_i` with sum `m=gM`. These are the loads remaining after the fixed seed has been placed.

**Lemma.** If the sum of the remaining loads in each of the two types is at least `kC`, all loads can be met exactly. Thus if each type has at least `βm` triangles to receive, it is sufficient that `g≥2k/β`.

The largest vertex load is at least `M`: the mass condition gives `m≥2kC`. Give the group of size `M` to any such vertex. Write `a_i` for the remaining demand, and `b_i=floor(a_i/C)`. In a type of size `s`, the remaining mass is at least `kC−M`, so

~~~text
Σ b_i > (kC−M)/C−s = k−s−1/2.
~~~

In particular the sum of these capacities is at least the number of vertices of the other type minus one. Choose integers `0≤c_i≤b_i` with sums `q−1` over the lows and `p−1` over the highs. This only uses the fact that each capacity may be used in any integer amount from zero to its maximum.

The positive integers `1+c_i` are the degrees of a tree on the prescribed bipartition. Indeed the degree sum on each side is `k−1`. For a side with just one vertex, a star realizes the degrees. Otherwise, since the total degree is `2k−2`, there is a vertex of degree one. The opposite side has some degree at least two: if all its degrees were one, their sum `k−1` would force the first side to have size one. Remove the chosen leaf degree and decrease one opposite degree of at least two by one. Induction gives a smaller tree, and attaching the leaf realizes the original degrees.

Fix an arbitrary edge of this tree. View its two ends as roots, with every other vertex having its parent on the path toward that edge. Each vertex has exactly `c_i` children. Process vertices starting at the outer leaves. Each time a child is processed, a nonnegative integer smaller than `C` can be charged to its parent. Consequently the demand `d_i` left at a vertex after its children are processed is nonnegative: the total charge is at most `c_i C≤b_i C≤a_i`. For each nonroot, use `ceil(d_i/C)` groups of size `C` shared with its parent. Give `d_i` triangles to the vertex and charge the difference to the parent. When `d_i=0`, use no group. Every charge is between zero and `C−1`, as required.

These steps can be planned before using any physical groups. The two roots have nonnegative remaining demands. Their sum equals the original mass less the singleton and all double groups already planned, so it is a nonnegative multiple of `C`. In particular enough groups exist. Split the remaining groups between the two ends of the root edge in any way that gives each its required total. This realizes the entire vector.

The same proof gives a direct check for individual load vectors: after assigning the singleton, it suffices to have `Σ floor(a_i/C)≥q−1` over lows and `Σ floor(a_i/C)≥p−1` over highs. The set-size or mass condition above is just a simple way to guarantee these inequalities. Full splitting including both endpoints of the interval is essential; the improved modular seed supplies this through its strip of unused vertex labels.

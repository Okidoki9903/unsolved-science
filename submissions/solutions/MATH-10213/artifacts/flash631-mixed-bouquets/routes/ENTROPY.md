# Counting two adjacent joints

Take a pure ordinary graceful snake seed with \(n\ge2\) triangles and zero at its initial private vertex. For \(t=2s+1\), use the bounded shifts of one fixed pair of permutations \(A_i,B_i=A_i+i\) on \(I=[-s,s]\). In each nonterminal seed triangle order its two new tips **with the continuing vertex first**. This assigns digit \(A_i\) to the continuing tip even when its old integer label exceeds that of the permanent private tip. Use one fixed order at the terminal triangle. All choices use the same order at every indexed triangle. The route construction supplies the same literal vertex-label set and indexed signed edge differences for every sequence of allowed shifts. Use the high cap for \(s=4,5\) or the split cap with four triangles for \(s=6\). The latter gives \(13n+4\) triangles. Each choice gives a unique maximum-degree root and a private largest label, as in the [construction and cap checker](replay.py).

For these fixed bases the orders \(9n+4,\ 11n+5,\ 13n+4\) admit respectively at least \(36^{n-2},\ 266^{n-2},\ 1459^{n-2}\) pairwise nonisomorphic cacti on the same vertex-label set with the same indexed signed differences as one another at the given order. The strongest of the three rates, measured in bits per triangle, tends to \(\log_2(1459)/13=0.8085203206\). The ordinary input order \(n\) and cap conditions of the route construction remain in force.

## What the graph determines

For a shift \(w\), put \(m_w(d)=\#\{i:w_i=d\}\). Define the signature of adjacent shifts \(z,w\) to be the following multiset of sorted integer lists, one list for each nonempty group indexed by \(a\):

\[
    \left\{\,\operatorname{sort}\left(m_w(A_i+z_i): z_i=a\right):
                    a\in I,\quad \exists i\ (z_i=a)\,\right\}.
\]

The omitted empty groups have known multiplicity. The signature follows from the rooted, unlabeled graph. At the relevant distance from the root, inspect every vertex with at least one outward triangle. For each such triangle, its two new tips support \(0\) and \(m_w(A_i+z_i)\) outward triangles. Counting the sum does not require distinguishing the two tips. Even if both are terminal, the triangle contributes one zero to its parent's list. The other layer vertices, including incoming permanent privates and any cap leaves at the first layer, have no outward triangles and are omitted. Sorting loses only ordering information. In particular **every overlapping adjacent pair** is readable at its own distance. The first seed triangle is fixed at zero shift, leaving a sequence of \(n-1\) free shifts and \(n-2\) observable adjacent pairs.

## Exact two-site inventories

| \(s\) | Valid shifts | Indexed second-site occupancies | Distinct adjacent signatures \(P\) | \(\log_2(P)/(2t)\) |
|---:|---:|---:|---:|---:|
| 4 | 41 | 40 | 1,143 | 0.564367 |
| 5 | 320 | 306 | 30,092 | 0.676231 |
| 6 | 2,094 | 2,010 | 368,593 | 0.711218 |

All valid shifts of each displayed base are included. Their outer partitions of the continuing digits happen to be distinct. Deduplicating the indexed occupancy vectors preserves every signature. With disjoint pairs this already gives \(P^{\lfloor(n-1)/2\rfloor}\) distinguishable graphs.

For exact integer comparison, start each group with its unary size \(1^k0\), followed by the unary codes of its sorted child degrees. Sort the group words by the integer obtained after adding a leading sentinel one. Concatenate the words after dropping those sentinels. Pad with the empty groups at the beginning. The resulting binary word has exactly \(4t\) bits: the \(t\) group sizes sum to \(t\), and the \(t\) child degrees also sum to \(t\), since \(A_i+z_i\) runs through the entire digit interval. The unary forms are uniquely decodable, so the codes are exact and fit in a 64-bit integer here. The [counter](pair_count.py) compares sorted integers; it also checks all outputs against literal tuple sets at \(s=4,5\). At \(s=6\) all 4,208,940 combinations enter the count. [Two-site receipt](counts.json)

## The gain from overlapping pairs

Form a finite state graph with one state per shift. In the backward reading a transition \(w\to z\) prepends \(z\) and emits the signature of the ordered pair \(z,w\). For any assigned positive integer state weights \(v\), put

\[
            F_i(v)=\sum_{\text{distinct emitted signatures }c}
                        \max\{v_j:i\to j\text{ emits }c\}.
\]

For each state and emitted signature retain one target attaining its maximum. From a fixed start state, different paths in this retained graph have different emitted words: at the first divergence their emitted signatures differ. If \(F_i(v)\ge Dv_i\) for every state, the sum of endpoint weights over paths of length \(h\) from state \(i\) is at least \(D^hv_i\), by induction. Start from a state of maximum weight. Then at least \(D^h\) different signature words occur. Prepending \(n-2\) shifts to this starting shift gives the claimed graph count. Reading the construction forward gives the same argument with the other direction of transition.

The [integer certificate](overlap.py) sets all weights initially to one and applies \(v_i\gets\max(1,\lfloor10^6 F_i(v)/\max F(v)\rfloor)\) eight times. It then checks every state inequality using integer arithmetic. The lower bounds in the two directions and the smallest residual \(F_i(v)-Dv_i\) in the backward direction were as follows.

| \(s\) | Forward \(D\) | Backward \(D\) | Minimum backward residual |
|---:|---:|---:|---:|
| 4 | 36 | 36 | 462,900 |
| 5 | 246 | 266 | 56,367 |
| 6 | 1,366 | 1,459 | 7,229 |

The choice of weights serves only to produce a certificate. These \(D\) are lower bounds; the optimal longer-word rate and the best choice of base are undetermined here. Even in the \(s=6\) construction the count of all \(2094^{n-1}\) shift sequences only bounds the number of distinct graphs from above. [Weighted receipt](overlap.json)

## Literal reconstruction

From this directory, run `python -I -B pair_count.py`, `python -I -B overlap.py` and `python -I -B literal_pairs.py` with NumPy installed. Each writes its receipt to stdout and leaves the recorded receipt unchanged. The literal replay orders the continuation first. It reconstructs each window from graph incidence and rooted distances alone and checks the full edge inventory, common signed partition, common labels, unique root and private maximum. At \(s=4\) one representative of every two-site signature gives 1,143 different unrooted order-40 graphs. At \(s=5,6\) the replay checks 250 order-49 and 250 order-56 graphs. In total 3,286 reconstructed windows agree with their predictions. [Literal replay](literal_pairs.py) · [Literal receipt](literal.json)

## Every sufficiently large order

Use the `s=6` ordinary seeds above in place of the profile-only seeds in the [outer substitution argument](ROUTES.md#independent-seed-substitutions-at-all-large-orders). In the notation there, for each chosen input snake order `m`, the seed order is `n=13m+4` and the number of seed types is at least `M=1459^(m−2)`. The maximum label is private and the vertex labels, indexed directed differences, and proper color map are common to the seeds. As in that argument, take `m=4⌈(log₂ N)²⌉+(N mod 2)`, choose the outer order parameters and use `K` independent branches. Their unlabelled multiset is recovered at the unique centroid. Taking distinct branch types gives at least `(M/K)^K` output graphs. Let `F(N)` be the maximum number of pairwise nonisomorphic `N`-triangle cacti in a family sharing one vertex-label set and one partition of the absolute edge differences into triangle triples. Use graceful labelings for `N≡0,1 mod 4` and strict almost-graceful labelings for `N≡2,3 mod 4`. With `Kn/N→1` and `log₂ K=o(m)`, this gives

`liminf_{N→∞} log₂ F(N)/N ≥ log₂(1459)/13 = 0.8085203206090685...`.

Here `N` counts output triangles. The lower limit runs over all positive integers, with the spectrum chosen by residue. In any triangle the three differences sum to twice the largest difference. At orders 2 and 3 modulo four the ordinary spectrum has odd sum, which explains why those orders require the hooked cap. Equality of the indexed directed triples implies equality of the unordered absolute-difference partition. The numerical certificates verify the finite inequalities. The topology and the limit follow from the written arguments. The separate estimate in [COLUMNS.md](../COLUMNS.md) gives an explicit threshold of `N≥2^40`.

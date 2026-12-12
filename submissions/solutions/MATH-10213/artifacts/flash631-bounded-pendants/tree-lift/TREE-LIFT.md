# Edge-triangulated trees with all tree labels consecutive

Replace each edge of a star with a path of two edges. Then keep each tree edge and join its endpoints to a new private vertex, making one triangle. Every triangle at the central vertex now has one pendant triangle. No central vane is bare. For a graph with \(n\) triangles and \(n/2\) arms, the construction gives a graceful labeling in the first family below and a strict almost-graceful labeling in the second.

\[
 2n+1=17\cdot49^i97^j
 \quad\hbox{or}\quad
 2n+1=13\cdot17\cdot49^i97^j,\qquad i,j\ge0.
\]

The first family is graceful, with \(n\equiv0\pmod4\). The second is almost graceful, with \(n\equiv2\pmod4\). In both families the original tree vertices receive **exactly** \(0,1,\ldots,n\), its edges have differences \(1,\ldots,n\), and a single Skolem pairing supplies the other two differences of each triangle. The intervals between successive certified orders have relative length tending to zero in each family. The proof does not establish every intervening order.

The construction also allows different numbers of pendant triangles on different vanes. For example, 70 pairwise nonisomorphic graphs of order 612, each with every central vane decorated, have the same literal set of vertex labels and the same Skolem table.

## The individual lift and an obstruction

Let the vertices of a gracefully labeled tree be the integers \(0,\ldots,n\). Write its edge of length \(k\) as \((a_k,a_k+k)\). Let \((p_k,q_k)\) be the row of length \(k\) in an ordinary or hooked Skolem table. Place the apex at \(n+a_k+q_k\). Its two incident edges have lengths \(n+q_k,n+p_k\). Together with the tree edge these use the whole row. The lift works exactly when the offsets \(a_k+q_k\) are distinct allowed slots. Every offset is positive. The ordinary allowed slots are \(1,\ldots,2n\); in the hooked case replace \(2n\) by \(2n+1\). This proves injectivity and the full required spectrum. Expanding a tree this way always gives a triangular cactus; no triangle can have all three vertices as cuts.

There is a restriction on the tree labeling even when the table may be chosen freely. Scan the physical slots downward from the largest one through the consecutive right endpoints above the largest left endpoint \(P\), skipping the hole if present. All their rows satisfy \(a_k=0\). Indeed the greatest right endpoint cannot move upward. Once all larger allowed slots have been occupied by their own unchanged right endpoints, the next one cannot move either. If there are \(r\) such slots, label 0 has at least \(r\) neighbors. The row starting at \(P\) ends at one of those slots, so some neighbor of 0 has label at most \(r\) in an ordinary table or \(r+1\) in a hooked table.

In particular **zero cannot be a leaf when \(n\ge3\)**. Its only edge would have to join \(n\). The maximum slot must then belong to that row. Its left endpoint, obtained by subtracting \(n\), is strictly below the second-largest allowed slot. This second slot is also right, since the only larger slot is already paired. It forces a second edge at zero. At \(n=2\) the hooked pairs \((3,5),(1,2)\) lift the tree edges \((0,2),(1,2)\). This restriction concerns the specified lift; a different labeling of the graph may still exist.

## A construction with ordinary seeds and ordinary or hooked caps

Let a tree of order \(n\equiv0,1\bmod4\) have a lift. Root it at tree label zero. Take a second lifted tree, called the cap, with any positive order \(s\). Put \(t=2s+1\) and \(N=tn+s\). For each old low label \(x>0\) reserve the disjoint interval \(tx+[-s,s]\); the cap gets \(0,\ldots,s\). Together they fill \(0,\ldots,N\).

Assume there are columns \((0,r,h,A)\) divided into groups with the following property. In each group every one of the six pairwise differences in the direction of increasing column position runs once through the *same symmetric set* of integers. The sets of different groups partition \([-s,s]\). Here \(A\) is a digit and does not denote the whole apex label.

For each old edge \(a<b\), with slots \(p,q\), prescribe the new physical pairs

\[
      \bigl(tp-s+A-h,\quad tq-s+A-r\bigr)
\]

for all columns. Every replicated physical slot \(ti-s+[-s,s]\) is filled once. The new gaps are \(t(b-a)+h-r\); thus all large gaps \(s+1,\ldots,N\) occur once. Place the cap rows after these slots by adding \(2tn\) to both endpoints of each pair. They supply \(1,\ldots,s\) as gaps. If the cap is hooked this gives the final hook at \(2N\), because \(N\equiv s\) or \(1-s\bmod4\) according as \(n\equiv0\) or 1. Both residues have the same ordinary/hooked status as \(s\).

On an edge meeting root 0, attach all new edges to 0. On any other edge choose one of the following rules independently **per group**.

| Rule | New low endpoint over \(a\) | New high endpoint over \(b\) | New apex offset relative to \(t(a+q)-s\) |
|---|---:|---:|---:|
| Match the two intervals | \(ta+r\) | \(tb+h\) | \(A\) |
| Attach all at the parent, parent \(a\) | \(ta\) | \(tb+h-r\) | \(A-r\) |
| Attach all at the parent, parent \(b\) | \(ta+r-h\) | \(tb\) | \(A-h\) |

The sign of the old edge is preserved since \(t>2s\). In each case the difference is the prescribed \(t(b-a)+h-r\). The digit at the child vertex runs bijectively through the group's support, even in the last case because the support is symmetric. Each newly created tree vertex therefore has exactly one edge toward the preceding level. The cap vertices connect to the expanded tree at zero. The low edges form a tree on all \(N+1\) low labels.

Each listed apex digit also runs bijectively through the same support. The whole set of apex offsets over one old edge is consequently

\[
                    t(a+q)-s+[-s,s].
\]

Different old offsets \(a+q\) yield disjoint intervals within \([1,2tn]\). The cap's offsets are its own valid offsets increased by \(2tn\), so they occupy only larger slots and respect the final hook. The individual lift criterion now proves the full construction. The table and the literal set of vertex labels are independent of every group choice.

With all nonroot edges matched, the construction gives \(t\) copies of each old branch sharing the old root, followed by the cap at that root. To see this, start from each of the \(t\) children obtained on an old root edge. Each matching across the next edge is a bijection, so that child receives exactly one copy of each prescribed successor. Continue down the finite tree. This proof does not require the digit at a vertex to be the same along a whole branch.

## Explicit columns and starting trees

A four-mark ruler is a set of four integers whose six positive differences are distinct. Take rulers whose positive differences partition \(1,\ldots,s\). For each ruler \(X\) and each even permutation \(\sigma\) of its four marks, write the column \(d_i=X_{\sigma(i)}-X_{\sigma(0)}\), \(0\le i\le3\). Its twelve columns form one group: every ordered pair of distinct marks occurs exactly once at each prescribed pair of positions. Add the all-zero column as a separate group. The supports are therefore the signed differences of individual rulers and \(\{0\}\). The construction uses the small ruler \((0,1,4,6)\) for \(s=6\), the four explicit rulers for \(s=24\), and eight for \(s=48\). The replay checks all six difference lists directly. Perfect difference matrices and their use in graph-label expansion have a substantial literature; the present step uses the six lists specifically to retain both the low tree's graceful labeling and its compatible physical Skolem pairs. [Earlier local four-color construction and ruler fixtures](https://github.com/Okidoki9903/unsolved-science/pull/3955) · [Perfect difference families and applications](https://arxiv.org/abs/2510.20446)

The [replay](replay.py) contains complete starting rows \((a,b,p,q)\) for \(n=6,8,12,24,48\). At 6 and 8 the intermediate vertices of the length-two arms are respectively \((1,5,6)\) and \((1,6,7,8)\); the leaves in the same order are \((4,3,2)\) and \((4,2,5,3)\). At 24 and 48 the intermediate labels are all even \(b\in[2,n]\), with leaf \(n+1-b\) at \(b\). The spoke gaps are the evens. The remaining absolute gaps \(|2b-n-1|\) run over all odds because exactly one of \((n+1+k)/2,(n+1-k)/2\) is even for every odd \(k\). The recorded literal pairs certify apex compatibility. For the order-12 seed, root 0 has neighbors \(1,3,11,12\), supporting the leaf pairs \((8,10),(5,9),(6,7),(2,4)\), respectively.

Starting from the ordinary four-arm seed \(n=8\), the all-matching operation with a pure length-two cap of size \(s=24\) or \(48\) preserves the shape and the ordinary residue. Since \(2N+1=(2s+1)(2n+1)\), these two steps multiply \(2n+1\) by 49 and 97. An optional final step with the length-two cap \(s=6\) multiplies it by 13 and gives the hooked residue. This proves the displayed families. For relative gaps, \(\log(97)/\log(49)\) is irrational by unique factorization. For every \(\epsilon>0\), finitely many of its nonnegative multiples modulo one meet each arc of length \(\epsilon\). Given a sufficiently large logarithmic target, choose one of these multiples just below it modulo one and fill the integer part with a nonnegative power of 49. The logarithmic error is at most \(\epsilon\log49\). The same argument applies after multiplying by 13.

For mixed loads, apply the \(s=24\) construction to the four order-12 forks. In each fork leave one of its two child edges entirely matched. On the other, choose \(j\) of the four nonzero ruler groups to attach at the parent, for independently prescribed \(0\le j\le4\). Of the 49 intermediate copies, the central one supports \(2+12j\) child triangles, \(12j\) copies support one, and \(48-12j\) support two. The cap adds 12 singly decorated vanes. Every hub vane is decorated. The center, incident to 208 triangles, is intrinsic since every other vertex is incident to at most 51 triangles. The multiplicities of loads \(14,26,38,50\) recover the multiplicities of \(j=1,2,3,4\); the remaining forks have \(j=0\). Thus all \(\binom84=70\) multisets give distinct graphs. Iterating full matching with an ordinary cap retains all the branch types, so the 70 alternatives also persist at infinitely many larger orders.

## Simpler fan and height-two constructions

If all new edges at each old edge attach at its parent, any \(s\ge1\) suffices without a four-row matrix. On each old slot interval \(ti-s+u\) pair the copies via the permutation

\[
  \pi(u)=\begin{cases}-s-u&-s\le u\le0,\\s+1-u&1\le u\le s.\end{cases}
\]

This reverses the two subintervals. The displacements \(\pi(u)-u\) in the first part are \(s,s-2,\ldots,-s\), and in the second \(s-1,s-3,\ldots,1-s\); hence every digit occurs. At each edge use either \(\pi\) or \(u\mapsto-\pi(-u)\). The tree edge is \((ta,tb+\pi(u)-u)\) for parent \(a\) and \((ta+u-\pi(u),tb)\) for parent \(b\). Its apex digit is respectively \(\pi(u)\) or \(u\). Thus all \(2^n\) independent choices give the same tree and labels and distinct physical tables, since the two permutations differ at zero. The case \(s=1\) sends \(n\) to \(3n+1\). [Earlier general fan expansion with multiplier \(6k+1\)](https://github.com/Okidoki9903/unsolved-science/pull/3783)

A direct smaller-order construction gives arbitrary one-tip loads \(\ell_1,\ldots,\ell_r\) summing to \(K\) on the vanes of the star, with the other vanes bare, at every \(n\ge12K+120\). It retains all low tree labels and uses a single published table at each order. Write \(n=4m+e\) as in the [four-residue fixed-bank table](https://github.com/flash631/unsolved-science/blob/47f0661f72d7813ec568681460f125207207df18/submissions/solutions/MATH-10213/artifacts/flash631-finite-census/every-table/UNIFORM.md). In \([\lceil4m/3\rceil+5,2m-5]\) take the odd gaps for \(e=0,1,-1\), or even gaps for \(e=2\). These are regular late rows with \(q_k=2m+(k+\delta)/2\), where \(\delta=1,3,1,4\) for \(e=0,1,-1,2\), respectively. The available band contains at least \(m/3-6\ge K\) gaps. Split the first \(K\) into consecutive blocks of sizes \(\ell_i\).

In a block with endpoints \(l,h\), put \(v=l+h-k\) for each gap \(k\). Replace the star edge of gap \(k\) by \((v,l+h)\). Each old leaf label in the block occurs once as \(v\), and the new common parent \(l+h\) is an untouched hub neighbor, above the band and at most \(n\). The new apex offset \(q_k+v=2m+l+h+(\delta-k)/2\) is strictly decreasing on the block. Different blocks give disjoint intervals because both the range of \(q_k\) and the range of \(v\) increase strictly between blocks. Every new offset lies in \([4m+4,5m+2]\), all left slots of the regular early rows in these four tables at the indicated orders. Thus no unchanged right offset collides. The resulting triangle loads at the distinct neighbors are exactly the specified \(\ell_i\).

## Verification and scope

Run **python -I -B replay.py** in this directory. It verifies every edge and vertex of the tree and all three edges of every triangle, including the skipped hooked vertex. It independently reconstructs the hub-vane loads from triangle incidence. It checks five starting trees, eight pure-spider orders, all 70 mixed load profiles on one table at order 612, all 256 threefold tables for the order-eight seed, and the four-residue direct construction. Small qualified witnesses were found by bounded search; their certification needs only integer comparisons. [Builder](lift.py) · [Replay record](replay.json)

The cut vertices of a fully decorated \(r\)-arm example induce a star on \(r+1\) vertices. For \(r\ge3\) this is outside the cut-path result. The longest underlying tree path uses four edges, so the long-spine construction with small decorations does not give this unbounded family. The earlier hub-padding result requires \(n\ge378K+94\), whereas here \(K=n/2\). The arbitrary-cactus conjecture, the omitted fully subdivided star orders and the existence of lifts for arbitrary graceful trees remain open in this work. No general prior-art or priority determination was made. [Cut paths, PR 3794](https://github.com/Okidoki9903/unsolved-science/pull/3794) · [Decorated long spines, PR 3938](https://github.com/Okidoki9903/unsolved-science/pull/3938) · [Hub padding, PR 3754](https://github.com/Okidoki9903/unsolved-science/pull/3754) · [Alkasasbeh, Dyer and Shalaby on windmills with pendant triangles](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf)

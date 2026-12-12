# One fixed Skolem table for every prescribed hub shape

Let \(G\) be a connected graph formed by joining triangles at single vertices, with a tree as its block incidence structure. Prescribe a vertex \(o\), let \(n\) be the number of triangles, and let \(K\) count the triangles missing \(o\). At every order

\[
                         n\ge1024(K+1)
\]

**one table depending only on \(n\) labels every such \((G,o)\)**. The hub receives zero. Each triangle uses the three edge differences of one row of the fixed table. Both tips of any hub triangle may support further triangles. The off-hub branches have arbitrary depths and degrees. For \(K=0\) the ordinary windmill construction works at every positive order.

At \(n\equiv0,1\bmod4\) the labels lie in \([0,3n]\) and the differences are \(1,\ldots,3n\). At \(n\equiv2,3\bmod4\) the labels lie in \([0,3n+1]\), the differences are \(1,\ldots,3n-1,3n+1\), and label \(3n\) is absent.

## The rows used in the proof

Write \(n=4m+e\) with \(e=0,1,2,-1\) at residues \(0,1,2,3\). Use the ordinary tables of Skolem and Bang or the hooked tables of Hilton and O'Keefe. Explicit paired slots \((p_i,q_i)\), indexed from zero, are given by the piecewise formula in the shared builder. Their gaps are \(1,\ldots,n\) exactly once. The slots partition \(1,\ldots,2n\), with \(2n\) replaced by \(2n+1\) in a hooked table. A row starts as the hub triangle \((0,n+p_i,n+q_i)\). [Formula implementation](check.py) · [Skolem, Theorem 2, including Bang's construction](https://doi.org/10.7146/math.scand.a-10490) · [O'Keefe](https://doi.org/10.7146/math.scand.a-10624) · [Hilton's table reproduced by Alkasasbeh, Dyer and Howell, Table 14](https://combinatorialpress.com/article/ars/graceful-labellings-of-variable-windmills-using-skolem-type-sequences.pdf#page=20)

All intervals below include their integer endpoints. Choose host indices \(I=[m/8,3m/8]\), early donors \(J=[3m/2,7m/4]\), and let \(X=[m,7m/2]\) be the available low labels. For \(i\in I\) write its pair as \((4m+i+a,8m-i+b)\). For \(j\in J\) the same expression has constants \(a',b'\). The following are the exact constants and the late donors \(G\). The last two columns give the possibilities for \(\delta=p+q-4m\) in \(G\) and the number of slots missing from \([1,4m]\) among its endpoints.

| \(e\) | \((a,b)\) | \((a',b')\) | indices of \(G\) | \(\delta\) | missing |
|---:|---:|---:|---|---|---:|
| 0 | \((0,0)\) | \((0,0)\) | \(2m+2,\ldots,4m-2\) | \(-1,1\) | 6 |
| 1 | \((2,2)\) | \((2,2)\) | \(2m+2,\ldots,4m-1\) | \(1,3\) | 4 |
| 2 | \((3,4)\) | \((2,3)\) | \(2m+1,\ldots,4m+1\) | \(4\) | 1 |
| \(-1\) | \((0,-2)\) | \((0,-2)\) | \(2m+1,\ldots,4m-3\) | \(-1,1\) | 6 |

For \(e=0,1\), put \(s=i-2m-1\) on \(G\). Its pair is \((s+2[\,s\ge m+e\,],4m-1+2e-s)\). For \(e=-1\), put \(s=i-2m\) and use \((s+2[\,s\ge m\,],4m-1-s)\). In those three cases all endpoints lie in \([1,4m]\), so counting distinct endpoints gives the last column. For \(e=2\), put \(s=i-2m-1\) and use \((s+1,4m+3-s)\) for \(0\le s\le2m\). Only \(2m+2\) is missing in \([1,4m]\). For \(K>0\) the order assumption implies \(m\ge256(K+1)\). All the index ranges above therefore stay within their stated formula pieces.

## Attaching a triangle at a high or a low

For a host \(i\) and one of its slots \(h\), a donor \((p,q)\) supplies

\[
                          (n+h,h-q,h-p).
\]

Keep a candidate if both lows belong to \(X\) and neither equals the host gap \(g_i=q_i-p_i\). Its three differences are \(q-p,n+p,n+q\). A left host slot \(h=p_i\) uses donors \(G\), and a right host slot \(h=q_i\) uses donors \(J\). At a low parent use only candidates from **left** host slots.

Each low \(x\in X\) belongs to at least \(m/16-10\) of these left-slot candidates. For \(x\le9m/4\) choose \(i\in[m/8,3m/16]\). Otherwise choose \(i\in[5m/16,3m/8]\). The slot \(t=4m+i+a-x\) lies between \(5m/8\) and \(27m/8+3\), inside \([1,4m]\). At most six distinct indices give a missing slot. For every other index its partner gives the second low

\[
                    y=4m+2i-x+2a-\delta,\qquad -4\le 2a-\delta\le7 .
\]

In the first interval \(2m-4\le y\le27m/8+7\). In the second \(9m/8-4\le y\le5m/2+7\). Both lie within \(X\). The first low equals \(g_i=4m-2i+b-a\) for at most one \(i\). The second equality \(y=g_i\) gives \(4i=x+b-3a+\delta\), so at most two further indices fail. The chosen interval has at least \(m/16-1\) integers. Different indices supply different highs.

At any given left high choose \(x\in[2m,9m/4]\). For *every* \(i\in I\) the same partner formula gives \(2m-4\le y\le11m/4+7\). Again at most six slots are missing. At most one donor hits the host gap because this requires the slot \(h-g_i\). It accounts for at most two choices of \(x\), and each remaining candidate is counted at most twice. This leaves at least \((m/4-9)/2\ge m/16-10\) candidates.

At a given right high the lows for \(j\in J\) are

\[
         j-i+b-b',\qquad 4m-i-j+b-a'.
\]

The first lies between \(9m/8-4\) and \(13m/8+4\), the second between \(15m/8-4\) and \(19m/8+4\). Both are in \(X\) and below \(g_i\ge13m/4-2\). Distinct donors give distinct candidates. There are at least \(m/4-1\) of them.

## Using the same rows for any shape

Let \(r\le K\) be the number of decorated hub triangles. Assign them any \(r\) distinct host rows in \(I\), in either tip order. The interval has at least \(m/4-1\) indices. Protect each selected row and mark both of its high tips occupied, including a tip with no descendants. Traverse the \(K\) off-hub triangles so every parent appears before its children. Choose a candidate through its parent \(v\), with its other two marks fresh and donor row unprotected.

When \(v\) is high, leave its hub row or previous attachment in place. When \(v\) is low, the candidate introduces a high \(n+p_i\). Require its host row \(i\) to be unprotected and \(g_i\) unoccupied. Replace that host by \((0,g_i,n+q_i)\). This keeps its three differences, releases \(n+p_i\), and uses a fresh private low \(g_i\). The gap filter on candidates ensures this new private tip differs from both candidate lows. The donor and its owner belong to disjoint index ranges.

To see that a legal choice exists, two specified distinct marks occur together in at most one candidate. A high and a low specify one physical donor slot. Two lows specify the donor gap, hence its row, and then the high. At a prescribed parent a given donor appears at most twice. After \(j<K\) placements at most \(r+2j\) rows are protected and at most \(2r+3j\) marks are occupied. There are exactly \(2j\) occupied lows. A high-parent step adds two lows. A low-parent step adds one low and one owner gap. Thus forbidden choices through \(v\) number at most

\[
 2(r+2j)+(2r+3j)+(r+2j)+2j=5r+11j\le16K .
\]

The terms respectively forbid a protected donor, an occupied new mark, a protected new owner and a new owner gap already occupied. The last two terms apply at a low parent only. Each owner has a unique high and each gap a unique owner. Every type of parent offers at least \(m/16-10\ge16K+6\) candidates. Place one and protect its donor and any reoriented owner.

Every new high could have appeared in only its own original hub row, whose left tip the reorientation removes. The original high at an unchanged hub tip never collides with a new low. Consequently at each step the new triangle meets the prescribed growing branches only at its parent. Its donor ceases to be a hub vane. After \(K\) steps exactly \(n-K\) hub vanes remain. Every row keeps its differences, proving the spectrum and the required shape. In hooked orders the missing physical slot \(2n\), together with \(X\subseteq[1,n]\), excludes vertex label \(3n\).

### Number of vertex-label sets

Keeping the root rows, their tip order and the traversal fixed, the same construction gives at least \(6^K2^{n-r-3K}\) distinct sets of labels. For this count reduce the occupied-mark term by \(r\). The \(r\) right root marks can never be *new*: at a high parent both new marks are low, and at a low parent the new high is left. Thus at step \(j\) there are at least \(16K-4r-11j\ge12(K-j)\) choices. Fix an ordering of the two new tips in each selected candidate. There are at least \(12^KK!\) placement sequences. A fixed set of \(K\) donors admits at most \(K!\) traversal orders and, given a donor and parent, at most two candidates. Hence at least \(6^K\) different donor sets occur.

Let \(F\) be the number of low-parent placements. Exactly \(r+K+F\) rows are protected, and exactly \(2K\) lows are occupied. Of these lows, \(F\) are the gaps of already protected owners. Among the remaining rows at least \(n-r-3K\) have an unoccupied gap. Independently replace any of these hub triangles \((0,n+p,n+q)\) by \((0,q-p,n+q)\). Each replacement inserts a fresh private label, with its gap distinguishing the choice. Among the original right marks \(n+q_i\), precisely the donor rows' marks are absent from the final labeling. Only selected hub roots introduce a right high in any attachment, and all their hub rows are retained. This recovers the donor set from the final vertex-label set and proves the product bound. The bare windmill gives all \(2^n\) subsets directly.

The same proof with a narrower set of rows makes the remaining pairs arbitrary. For a separate budget \(b\ge K\), at most \(1480(b+1)+3\) pairs need be fixed at every \(n\ge4800(b+1)\). [Sparse prescription and completion proof](SPARSE.md)

## Relation to previous results and checks

The earlier one-hub theorem proves the smaller sufficient threshold \(378K+94\) by constructing a pairing prefix for the given graph. Here the table can be printed before the graph is supplied. The earlier arbitrary-input theorem accepts *every* supplied table with \(n\ge10000(K+1)\), subject to one decorated tip per decorated hub vane. The construction above permits both tips and specifies the table. The threshold \(1024(K+1)\) is sufficient. The general unpadded cactus problem remains open. [Earlier one-hub construction and comparison](https://github.com/Okidoki9903/unsolved-science/pull/3754) · [Arbitrary-input rooted-piece theorem](ROOTED-FOREST.md)

Run **python -B uniform_audit.py** from this directory. The 24 off-hub triangles in the recorded prescription extend both tips on each of three hub vanes. The replay checks every edge difference, all vertex labels, the rooted incidence with named tips, and an independent unordered rooted-shape reconstruction. It includes orders 1023–1026 and 25600–25603, the latter at or above the stated threshold. The smaller cases store every changed triangle in literal coordinates and recover the others directly from their original rows. Eight complete menu scans check every parent, including both endpoints of the low interval. Sixteen bare windmills and four deliberate input or output errors exercise the boundary conditions. Twenty lower-order runs exhausted the deterministic greedy choices. [Builder](uniform.py) · [Replay](uniform_audit.py) · [Recorded checks](uniform-replay.json)

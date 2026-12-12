# Using any Skolem table on a windmill with prescribed branches

Start with a windmill of triangles meeting at one vertex. On either or both free vertices of each triangle, attach any prescribed number of further leaf triangles. Let \(K\) count these added triangles and let \(n\) count all triangles. If \(K\ge1\) and \(n\ge86K\), **every** ordinary or hooked Skolem table of the required order labels this graph. The central vertex receives zero. Each input table gives at least \(3^K\) distinct sets of vertex labels on the same graph. For \(K=0\) the original windmill works at every order with every table.

The prescription includes how the two loads are paired on each original triangle. For example, seven leaves on one private vertex and three on the other specify a different local shape from seven and three leaves on different original triangles. When each original triangle uses just one of its two private vertices, a stronger sufficient bound appears below.

## Moving one triangle

An order-\(n\) table consists of one pair \((p,q)\) for each difference \(q-p=1,\ldots,n\). In an ordinary table the endpoints partition the integers from 1 to \(2n\). In a hooked table the last slot \(2n\) is replaced by \(2n+1\). Start with the triangles \((0,n+p,n+q)\). Each triangle has edge lengths \(q-p,n+p,n+q\).

For a prescribed attachment at an existing high label \(n+s\), choose a pair with \(q<s\) and \(s-p\le n\). Replace its original triangle by
\[
                         (n+s,\ s-p,\ s-q).
\]
Both new labels lie in \([1,n]\). Direct subtraction gives exactly the original three edge lengths. Once \(s\) is fixed, each occupied low mark forbids at most one pair, since all the input endpoints are distinct. A reflected triangle has only one high vertex, which identifies its attachment. The hub triangles have one zero and two high vertices. The hooked label \(3n\) is absent throughout.

Taking the union of the row triples gives the edge lengths \(1,\ldots,3n\) at ordinary orders. At hooked orders the edge lengths are \(1,\ldots,3n-1,3n+1\). Thus the resulting labelings are graceful and almost graceful, respectively.

## Counting pairs across a cut

Number the slots in increasing order from 1 to \(2n\). This changes only the last hooked slot, reducing it by one. For any \(c\) pairs the sum of their lengths in these ranks is at most \(c(2n-c+1)/2\), the sum of the \(c\) largest original differences. At any cut between ranks, \(c\) pairs crossing the cut use \(c\) distinct positions on each side. Their lengths sum to at least \(c^2\), by taking the closest \(c\) positions on each side. Hence every cut has \(c\le(2n+1)/3\) crossings.

## How far apart can two bad anchors be?

Use ranks \(1,\ldots,2n\), compressing the last hooked slot by one. A slot is bad if its physical anchor has fewer than \(t\) eligible donors, where \(t\) is a positive integer. For each rank \(z>n+1\), its window consists of the \(n\) ranks from \(z-n\) through \(z-1\). If \(k_z\) pairs lie inside, then exactly \(k_z\) pairs lie entirely outside, since both parts have size \(n\). An ordinary bad anchor has \(k_z\le t-1\). The same holds at every hooked rank except the last one, where the extra physical unit can invalidate one complete pair and \(k_z\le t\).

Consider two such windows at ranks \(z_1<z_2\). Write \(d=z_2-z_1\). The \(d\) positions \(B\) that leave the first window are consecutive, and the \(d\) entering positions form \(D=B+n\). Let \(r\) count pairs joining \(B\) to \(D\). Then
\[
                         d-r\le k_{z_1}+k_{z_2}.
\]
To count the remaining endpoints in \(B\), charge the pairs entirely inside the first window and those entirely outside the second. A pair from \(B\) to a position that stays inside is counted in the first group. A pair from \(B\) to a position that stays outside is counted in the second. A pair inside \(B\) is counted in both, once for each endpoint.

Number the positions within each of \(B,D\) from \(1\) to \(d\). A joining pair using indices \(i\) in \(B\) and \(j\) in \(D\) has length \(n+j-i\). Every participating endpoint is at rank at most \(z_2-1<2n\), so the physical lengths equal the rank lengths even for a hooked table. The \(r\) deficits \(i-j\) are distinct nonnegative integers, since the original lengths are distinct and at most \(n\). The sum of the \(i\)'s is at most the sum of the largest \(r\) indices in \(B\), and the sum of the \(j\)'s is at least the sum of the smallest \(r\) indices in \(D\). Therefore
\[
          \frac{r(r-1)}2\le \sum(i-j)\le r(d-r).
\]
Consequently \(r\le2(d-r)+1\), including when \(r=0\), and \(d\le3(k_{z_1}+k_{z_2})+1\). Two distinct bad positions have \(k_{z_1}+k_{z_2}\le2t-1\), so their separation is at most \(6t-2\). The whole late range contains at most \(6t-1\) bad positions.

For a bad prefix anchor \(z\le n+1\), there are at most \(t-1\) complete pairs before it. At most \((2n+1)/3\) other pairs cross the cut, by the cut-length estimate above. Thus \(z\le(2n+1)/3+2t-1\). Combining the two ranges, the number of rows having two good endpoints is at least
\[
                       n/3-8t+5/3 .
\]


## Using different hosts for one-sided and two-sided loads

Let \(u\) retained triangles carry leaves at one tip and \(v\) carry leaves at both tips. In particular \(u+2v\le K\). Reserve for the first group the \(u\) rows with largest right endpoints. Choose \(v\) further rows with two good endpoints using \(t=3K+v\). There are enough rows even after the reservation if
\[
                  n\ge72K+27v+3u-5.
\]
Its right-hand side is at most \(85.5K-5\).

Place all leaves of the two-sided group first. No reserved one-sided host can donate, since its right endpoint exceeds every anchor used in this group. At each placement after \(i\) leaves, the \(v\) protected two-sided hosts, the \(i\) moved rows and the \(2i\) occupied low marks together exclude at most \(v+3i\) candidates. This leaves at least \(3(K-i)\) choices.

When \(u>0\), put each remaining leaf at the right endpoint of its chosen host. From the central cut bound, both rank halves contain at least \(\lceil(n-1)/6\rceil\) complete pairs. In the upper half remove the at most \(u\) rows whose right endpoints are at least the smallest reserved right endpoint. All remaining rows are eligible at every one-sided host. They start at physical position at least \(n+1\) and end strictly before each host. Excluding the same \(v+3i\) candidates again leaves at least \(3(K-i)\) choices provided
\[
                 \lceil(n-1)/6\rceil \ge u+v+3K .
\]
Under \(n\ge86K\) both displayed conditions hold. The sharper pair of sufficient conditions can be used directly, omitting the first if \(v=0\) and the second if \(u=0\).

The \(K\) stages yield at least \(3^K K!\) ordered choices. For any final set of vertex labels, the missing high labels identify all moved rows. Each set of \(K\) rows has at most \(K!\) orderings. Each reflected triangle meets the retained windmill at its prescribed anchor and adds two fresh low marks. Original rows and reflected rows both realize their original edge triples. The two high differences in each triple also recover that row of the input table.

## Larger single-sided fans

At the cut between ranks \(n\) and \(n+1\), both halves contain the same number \(u\) of complete pairs. The cut bound gives \(u\ge\lceil(n-1)/6\rceil\). Choose the \(w\) largest right endpoints \(q\) in the table as the hosts on \(w\) different original triangles. Among the pairs lying wholly in the upper half, at least \(u-w\) have their right endpoint below all these hosts. Every such donor works at every selected host, since its physical left endpoint is at least \(n+1\) and every host is at most \(2n+1\).

Suppose only one vertex per decorated original triangle carries leaves. Write \(L\) for the largest load and \(K\) for the sum of all loads. Place the largest group last. Within a group distinct donor pairs have disjoint translated low marks. When \(i\) leaves have been placed, each previous leaf on a different host forbids at most two further rows, in addition to the \(i\) used rows. At every step there are at most \(K-L\) earlier leaves on other hosts. Thus
\[
                  \left\lceil (n-1)/6\right\rceil
                         \ge w+3K-2L
\]
is sufficient for every table. For one second hub the condition is simply \(K\le\lceil(n-1)/6\rceil-1\). Counting the eligible donors for an individual input can give larger ranges.

## A second layer of leaves from any input table

Choose the complete lower-half row \((p,q)\) with largest right endpoint. There are \(a\ge\lceil(n-1)/6\rceil\) complete rows in this half; assume \(a\ge1\). Put \(g=q-p\) and \(s=q+g\). Since \(q<s\le2n-1\), slot \(s\) belongs to a different row, which remains on the windmill. Replace \((0,n+p,n+q)\) with \((g,n+q,n+s)\). This triangle meets the retained windmill at \(n+s\) and introduces the high mark \(n+q\).

Choose any \(K\) of the \(a-1\) other lower-half rows. Each \((c,d)\) satisfies \(d<q\) and gives a leaf \((n+q,q-c,q-d)\) at the new high mark. All translated low marks are positive and at most \(n\). Different donor endpoints give different marks, and none equals \(g\), since that would require the original endpoint \(p\). The row containing \(s\) cannot be among these donors, as its right endpoint is at least \(s>q\). Thus all \(a-1\) potential leaves work together. Their attachment triangle is itself attached to a private vertex of a retained windmill triangle. Choosing \(K\) of them gives at least \(\binom{a-1}{K}\) different vertex-label sets: their missing high labels determine their donor rows. This includes \(K=0\).

## Relation to earlier work

Dyer, Payne, Shalaby and Wicks give particular pivot configurations for windmills with two pendant triangles. Alkasasbeh, Dyer and Shalaby cover three pendants, including shapes outside the two-level family here. Here the input table is arbitrary at a sufficiently large order. The construction preserves every difference triple and permits linearly many independently prescribed leaves, including attachments on both vertices of the same vane. The final construction supports a fan one level farther from the windmill. [Dyer et al., 2012](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf) · [Alkasasbeh et al.](https://arxiv.org/abs/2006.16396)

[Standalone checker and exact replay](CHECKS.md)

The [rooted-forest theorem](ROOTED-FOREST.md) permits arbitrary depth and branching on one tip of each selected vane. Its size bound is linear in the number of attached triangles.

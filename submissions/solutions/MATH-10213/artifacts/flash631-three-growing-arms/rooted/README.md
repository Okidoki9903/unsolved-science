# Arbitrary rooted decorations on a Skolem spine

Let \(n=4m+e\) count triangles, where \(e\in\{-1,0,1,2\}\). Take a pure triangular snake with \(n-K\) triangles and add \(K\ge1\) triangles in arbitrary rooted triangular cacti. Attach these decorations to the private vertices of distinct spine triangles, with the host positions described below. Several new triangles may meet the same vertex. There is no restriction on the degrees, number of branches, or depths inside the decorations.

Assume
\[
 m\ge4096(K+2).
\]
The host positions are regular late G rows \(j\) with \(\lceil m/4\rceil\le j\le\lfloor m/2\rfloor\), and successive specified \(j\)'s differ by at least two. The G row numbers are the same in the retained spine, because each omitted regular row lies after every host. The construction gives a graceful labeling for \(e=0,1\), and an almost-graceful labeling for \(e=-1,2\) with vertex label \(3n\) omitted. The edge differences are \(1,\ldots,3n\) or \(1,\ldots,3n-1,3n+1\), respectively.

## The spine banks and their preserved rails

Use the four [Skolem banks](#slot-bank-inventories). The checker lists the slot formulas directly. A pair \((p,q)\) supplies width \(n+q\), gap \(q-p\), and the three differences \(q-p,n+p,n+q\). Let \(b=[e=-1,\ m\equiv1\bmod3]\) and \(\eta=[m\text{ even}]\). The G row with local index \(j\) comes from bank index \(I+j\), where \(I=2m+[e\ne-1]\). The parameters needed here are as follows.

| \(e\) | Last regular G index \(\ell\) | Host shift \(\chi\) | Last G width \(W_0\) | Last G gap \(\gamma\) | Unused early-high residue \(\rho\) |
|---:|---:|---:|---:|---:|---:|
| \(-1\) | \(2m-3\) | \(b\) | \(6m+1\) | \(3\) | \(8m+1\bmod3\) |
| \(0,1\) | \(2m-3+e\) | \(2e-1\) | \(6m+2+2e\) | \(3\) | \(8m+3e+2\bmod3\) |
| \(2\) | \(2m\) | \(\eta+2\) | \(6m+5\) | \(2\) | \(8m+6+\eta\bmod3\) |

The host's private low is \(5m+\chi-\lfloor3j/2\rfloor\). At distance \(d\) from the last G row, the tail has width \(W_0+d\) and gap \(\gamma+2d\). We choose distinct even distances \(2\le d\le192(K+2)\). Since this upper bound is at most \(3m/64\), all selected rows lie past \(m+1\) and after every host. In particular the rows are within the tail formula and omit no two adjacent original G rows.

For \(e=2\), choose \(R=K\) such rows. For \(e=-1,0,1\), also withhold the separate gap-one Z row. If \(b=1\), splice Z at \((m+1,m+2,6m+1)\) between H and F and shift F and later rails by one. Then use \(R=K\) regular donors. Otherwise reserve Z for the last decorated triangle and use \(R=K-1\) regular donors.

All removed G indices have parity \(\ell\). The retained spine shrinks right first for \(e=0,1,2\), left first for \(e=-1\), alternating thereafter. If a removed G index is \(h\) and there are \(v\) earlier omissions, the index after its skip is \(I+h-v\). Thus the additional units alternate sides, with the first going left exactly when \(\ell\) is odd. The removed last row case is avoided by \(d\ge2\). There are exactly \(\lfloor(R+[\ell\text{ odd}])/2\rfloor\) extra units on the left. For integer \(\ell,R\),
\[
 \left\lceil\frac{\ell-R}{2}\right\rceil+
 \left\lfloor\frac{R+[\ell\text{ odd}]}2\right\rfloor
 =\left\lceil\frac{\ell}2\right\rceil .
\]
Consequently the final left rail \(U\) is exactly \(2m-1\) at ordinary orders, \(2m+\eta\) for Hilton, and \(2m+b\) for O'Keefe. These formulas include \(R=0\). The spine has \(n-K\) triangles under each of the three choices of Z.

### Tip selection

Each G high \(L_h+n+p_h\) strictly increases. The first is \(5m+2\) at ordinary orders, \(5m+\eta+3\) for Hilton, and \(5m+2+b\) for O'Keefe. Each lies above H and F's private tips when those rows are present. Every regular G gap exceeds its remaining width loss, so its high is below the final right rail. Use these highs except at the specified hosts, where the low is chosen instead. The final right rail is greater than \(6m+1\).

At ordinary orders use H and F lows \(5m-1+2e,3m-1\). Choose a regular early low if it is above \(U\) and differs from \(3m-1\), otherwise high. The lower candidates strictly decrease from \(4m\), and the higher ones increase to below \(11m+3e\). The high stream uses residues \(8m+3e,8m+3e+1\bmod3\). A switch using F's low has high at most \(9m+1+3e\), and a switch because of \(U\) has high at least \(10m+3e\). This follows by summing the two candidates to \(12m+3e-[i\text{ odd}]\). Both switched types lie in the macro gap \((9m-1+3e,11m+3e)\).

For Hilton use lows \(2m+3\) on A and \(5m+\eta+1\) on F, and the skipped label at C's outgoing two-unit step. Use the regular early low if above \(U\) and different from A, otherwise high. Every regular B low exceeds \(2m+3\), so B never switches. The D highs are \(8m+4+\eta+\lfloor3i/2\rfloor\), with the chosen range \([10m+1+2\eta,11m+2+\eta]\) because a switch requires a low at most \(2m+3\). They miss \(\rho\) and lie in \((9m+5+\eta,11m+5+\eta)\). C's reserved tip is below the left endpoint at F or above the right endpoint at F. The first step skips \(3n\).

For O'Keefe use A, H, and F lows \(4m-1,5m-1,3m+b\). The regular early lows and highs are \(4m-1-\lfloor3i/2\rfloor\) and \(8m+\lceil3i/2\rceil\). Choose a low above \(U\) and different from F, otherwise high. The F switch is impossible for \(m\equiv0,1\bmod3\), and gives \(9m\) for \(m\equiv2\bmod3\). Since the sum of the candidates is \(12m-1+[i\text{ odd}]\), the rail switches are at least \(10m-1-b\). All chosen highs are below \(11m-1\), strictly above the macro gap's lower edge \(9m-1+b\), and miss \(\rho\). In the splice case the G highs for \(h<m\) are \(5m+1+\lceil3h/2\rceil\), missing \(6m+1\) by \(m\equiv1\bmod3\). Those at \(h\ge m\) exceed it. The first two-unit left move skips 1, and reflection at the top moves the missing label to \(3n\).

In every case \((4m+1,5m-1)\) is clear except at the host labels. The macro right gap at residue \(\rho\) is clear as well. These are the two intervals used by the decoration.

## Labeling arbitrary rooted decorations

List the decoration blocks in an order where each attaches to an existing vertex and introduces two fresh vertices. This is possible in a rooted triangular cactus because its incidence graph between blocks and vertices is a tree. Root vertices are the designated spine privates. Every step can attach to a vertex that has already received many decoration blocks. If Z is reserved, choose a block whose two child vertices have no added descendants and arrange for it to be last. On the unique path from that decoration root to the final block's parent, assign the low child at every regular step to the next vertex on the path. Both children of a newly placed block are fresh, so this choice preserves all prescribed adjacencies.

Write a low label as \(u\) and a high label as \(W_0+u\), where \(u\) is its normalized coordinate. All normalized coordinates, including the root labels, will stay in
\[
 [17m/4-1,37m/8+4].
\]
The root labels lie there by the chosen bounds on \(j\) and \(-1\le\chi\le3\). They differ by at least three, since the sites differ by at least two. We keep every pair of different normalized coordinates at distance at least two. In particular low and high labels are different from all prior labels except their intended attachment.

For a candidate distance \(d\), set \(g=\gamma+2d\). At an anchor with normalized coordinate \(u\), choose positive direction when \(u\le9m/2\), negative otherwise. The two fresh coordinates are in the table. The coordinate listed in the high column has \(W_0\) added to get the actual label.

| Anchor type | Direction | New low | New high, normalized |
|---|---|---:|---:|
| Low | positive | \(u+g\) | \(u+d\) |
| Low | negative | \(u-g\) | \(u-\gamma-d\) |
| High | positive | \(u+\gamma+d\) | \(u+g\) |
| High | negative | \(u-d\) | \(u-g\) |

Each row of the table uses the exact differences \(g,W_0+d-g,W_0+d\). For example a positive high anchor has high endpoints \(W_0+u,W_0+u+g\) and the low is \(W_0+u+g-(W_0+d)\). The other three follow from placing one pair of joints at gap \(g\) and the third label at distance \(W_0+d\) from the farther joint.

Require the actual high labels to have residue \(\rho\bmod3\). For a low anchor this gives \(d\equiv\rho-W_0-u\bmod3\) in the positive direction and \(d\equiv u-\gamma+W_0-\rho\bmod3\) in the negative direction. For a high anchor the original high already has residue \(\rho\), so choose \(d\equiv\gamma\bmod3\), making \(g\) a multiple of three. This congruence and the even parity of \(d\) give one residue class modulo six.

There are at least \(32(K+2)-1\) eligible distances in \([2,192(K+2)]\). Fewer than \(K\) have been used. There are at most \(3K\) old normalized marks because there are at most \(K\) roots and two new labels per earlier block. For each old mark, testing equality of either new affine coordinate to that mark or its two immediate neighbors forbids at most six values of \(d\). This is at most \(18K\) more exclusions. Each fresh coordinate has nonzero slope in \(d\), and their mutual distance is either \(d\) or \(\gamma+d\), both at least two. Thus a permitted \(d\) always exists.

The chosen direction keeps both new coordinates in the stated interval. Both move in the chosen direction by at most \(3+384(K+2)<m/8\). Even if a move crosses the midpoint \(9m/2\), this bound is smaller than the distance from that midpoint to either end of the interval. It works along a path of arbitrary depth. The low interval is wholly inside \((4m+1,5m-1)\). The physical highs are in \([41m/4,85m/8+9]\), inside every macro right gap, and their residue prevents collision with the early tips. The construction has therefore used a distinct tail row for each regular block without unwanted label identifications.

## The reserved last block

If Z is needed, its parent has a low label \(u\) by the protected route. Attach Z at \((u,u-1,u+W_Z-1)\), where the gap-one width \(W_Z\) is \(5m+1+2e\) for the ordinary banks and \(5m\) for unspliced O'Keefe. The label \(u-1\) is free because every other normalized mark differs from \(u\) by at least two. It is also in the low lane. The far private is in \([37m/4-2,77m/8+6]\), above any F-driven early high and strictly below all rail-driven early highs. It lies in the macro gap below the regular decoration highs. This argument also works when there were no regular donors, in particular \(K=1\).

All ordinary spine intersections are between successive blocks because each successive pair of moves changes both rails. The checked O'Keefe splice replaces one adjacency by two. Each new decoration vertex is fresh except for its intended shared parent, and inherited labels are reused each time that abstract parent occurs. This yields exactly the prescribed rooted cacti on the spine. Since all bank rows have now been used with their exact three edge differences, the labeling has the claimed spectrum.

## Subdivisions of every fixed binary block-tree skeleton

Let \(T\) be an unrooted tree with \(b_T\ge1\) vertices of degree three and every other vertex of degree one. Subdivide its edges into paths of blocks. Choose a leaf-to-leaf path through \(h\) branching vertices to be the spine. As \(m\) grows, put the \(h\) hosts in separated intervals of length proportional to \(m\) within the permitted site interval. For example give host \(i\) the interval from \(m/4+(i-1)m/(4h)\) to \(m/4+(2i-1)m/(8h)\), rounded inward.

There are \(2b_T-h\) edges of \(T\) outside that path. For each choose independently a length from \([c m,2c m]\), counting its new blocks, including the endpoint away from the spine. For fixed \(T\) choose a positive \(c\) small enough that \(2c(2b_T-h)\le1/8192\). Their total \(K\) then satisfies the theorem for large \(m\). These lengths specify arbitrary rooted decorations at the hosts. The intervening spine segments have lengths proportional to \(m\) by the host spacing. Both outer spine lengths are proportional to \(m\) because the host indices are near \(2m+[m/4,m/2]\) and \(K\le m/8192\). Thus all \(2b_T+1\) segments grow proportionally to the order.

There are \(\Theta_T(m^{2b_T})\) choices. At most \(|\operatorname{Aut}(T)|\) choices describe any one unlabelled subdivided tree, because the original degree-three and leaf vertices are recovered by suppressing degree-two vertices. The full subdivision class has \(\Theta_T(m^{2b_T})\) shapes by counting ordered nonnegative subdivisions of its \(2b_T+1\) edges. Hence the constructed family gives a positive lower limiting fraction of the class in every residue. The corollary includes noncollinear branching skeletons.

## Slot-bank inventories

The original slot formulas are in [check.py](check.py). Here is the interval proof that the four banks used by the checker supply the claimed pairs and gap sets. [Skolem, 1957](https://doi.org/10.7146/math.scand.a-10490) · [O'Keefe, 1961](https://doi.org/10.7146/math.scand.a-10624) · [Hilton's pairing as reproduced by Alkasasbeh, Dyer and Howell](https://combinatorialpress.com/article/ars/graceful-labellings-of-variable-windmills-using-skolem-type-sequences.pdf#page=20)

* For \(e=0,1\), the G lower slots and Z fill \([1,2m-1+e]\). H and F supply \(2m+e,2m+1+e\). The upper G slots fill \([2m+2+e,4m-2+2e]\), followed by F's upper slot \(4m-1+2e\). The early lower slots run from \(4m+2e\) to \(6m-1+2e\), and the early upper slots from \(6m+1+2e\) to \(8m+2e\). H fills the single slot \(6m+2e\). The early gaps are the positive even numbers through \(4m\). The odd G gaps are \(3,\ldots,2m-3\) and \(2m+1,\ldots,4m-3+2e\), in steps of two. H, F and Z give the other odd gaps \(4m-1+2e,2m-1,1\).
* For \(e=2\), the lower G slots are \([1,2m+1]\), then F uses \(2m+2\), and the G upper slots are \([2m+3,4m+3]\). The B and D lower slots fill \([4m+4,6m+1]\). A and F use \(6m+2,6m+3\), followed by D's upper slots \([6m+4,7m+3]\), the two C slots \(7m+4,7m+5\), and B's upper slots \([7m+6,8m+3]\). A's upper slot is \(8m+5\), with hook \(8m+4=2n\). The G gaps are the positive even numbers through \(4m+2\). The B odd gaps range from \(2m+5\) through \(4m-1\) and the D odd gaps from 3 through \(2m+1\). Add A, C and F with gaps \(2m+3,1,4m+1\).
* For \(e=-1\), the G lower slots and Z fill \([1,2m-1]\). H and F supply \(2m,2m+1\). Upper G slots fill \([2m+2,4m-2]\), then F and A give \(4m-1,4m\). The early lower slots run from \(4m+1\) to \(6m-2\), and the early upper slots from \(6m\) to \(8m-3\). H uses \(6m-1\). The A upper slot is \(8m-1\), leaving hook \(8m-2=2n\). Regular early gaps and H give the even values through \(4m-2\). The G odd streams are \(3,\ldots,2m-3\) and \(2m+1,\ldots,4m-3\). A, F and Z supply \(4m-1,2m-1,1\).

All regular early width drops in the ordinary banks are one. At H the rails are \(m,11m+3e\), and F moves right to \(9m-1+3e\). For Hilton the first right move has width decrease two. C's outgoing move also has width decrease two, adding a left unit exactly when \(m\) is even. The rails at F are \(m+\eta,11m+5+\eta\), and the first G row moves the right rail to \(9m+5+\eta\). For O'Keefe the first left move has width decrease two, with rails \(\lceil i/2\rceil+1,12m-2-\lfloor i/2\rfloor\) thereafter through H. Its rails at H are \(m+1,11m-1\). F moves the right rail to \(9m-1\) without a splice, or uses \((m+2,9m)\) after the splice. The inserted Z shares the old left endpoint \(m+1\) only with H and the new endpoint \(m+2\) only with F. Earlier left rails are at most \(m\) and later ones at least \(m+3\). These facts give the initial macro gaps and all host formulas used in the proof.

## Replay

Run python -I -B -O check.py. The input names the hosts \(0,\ldots,h-1\) in increasing site order. Decoration row \(i\) names its existing parent and introduces the abstract vertices \(h+2i,h+2i+1\). The checker emits one row at a time and maintains the exact correspondence between abstract vertices and physical labels in dense arrays. Thus it checks intentional multiple uses of a high-degree attachment as well as unintended intersections. It also checks every row's differences, the full slot and edge inventories, the vertex hook, and the predicted rail accounting.

The one-processor replay passed 16 complete cases containing 2,080,807 triangles. It covered all four residues, both signs on both anchor types, the gap-one splice and reserve cases, and four instances with \(K=1\) and no regular omissions. It also checked a root of degree 28, long prescribed decoration paths, two families with noncollinear branching, and seven hosts at minimum spacing. Four invalid controls were rejected. [Saved replay](replay.json)

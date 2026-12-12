# A linear bound for Rosa's labeling at a prescribed hub

Let $G$ be a triangular cactus with $N$ triangular blocks, fix a vertex $o$, and let $d$ count the triangles that do not contain $o$. If
$$
                          N\ge 378d+94,
$$
then $G$ has a labeling as predicted by Rosa, with label zero at $o$. When $N\equiv0,1\pmod4$ the vertex labels lie in $[0,3N]$ and the edge differences are $1,\ldots,3N$. At the other two residues the labels lie in $[0,3N+1]$ and the differences are $1,\ldots,3N-1,3N+1$. All vertex labels are distinct. The threshold is sufficient and can be smaller for a given core. The conclusion applies even when the triangles away from the hub form a long chain or many branches.

Delete the plain hub triangles, those whose two other vertices belong to no further block. If $d=0$, the classical windmill construction applies at every order. Otherwise the remaining rooted core has $e$ triangles. Each retained hub triangle has a different off-hub descendant, so $d+1\le e\le2d$. The construction gives a symbolic prefix of order $S=9p+4$, where $p=4\lceil7e/4\rceil$. It contains this exact core and only plain additional hub triangles. Its labels can be evaluated at any final order $n\ge S$, and a Langford suffix gives the desired labeling at every $n\ge3S+1=27p+13$. [Skolem windmills and Langford extensions](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf) · [Simpson's pairing theorem](https://doi.org/10.1016/0012-365X(83)90008-0)

## Assigning integers to the core

Root the block–vertex incidence tree at $o$. Give the root color A. Traverse the triangles outward. Each triangle contains one previously colored vertex and two new vertices. Give those two the remaining colors from A, B and C. Thus each triangle has exactly one of each color.

Set $D=3e$. Give A vertices marks $x$, B vertices marks $v$, and C vertices marks $t$. We need the marks within each color to be distinct, and the following identities on every triangle:
$$
              t=x-v,\qquad s=x+v .
$$
All $e$ values of $s$ must also be distinct. The root has $x=0$. The other A marks lie in $[D+1,4D]$, and all B marks lie in $[1,3D]$. A C vertex created at a root triangle has a mark in $[-D,-1]$; every other C vertex has a mark in $[1,2D]$. These are integer intervals.

If the known vertex in the next triangle is the root, choose any $v\in[1,D]$ and put $t=-v$. Otherwise use the following choices, imposing the stated ranges on the two new vertices.

| Known mark | Free mark and admissible interval | Other new mark |
|---|---|---|
| $x>0$ | $t\in[1,2D]\cap[x-3D,x-1]$ | $v=x-t$ |
| $v$ | $t\in[1,2D]\cap[D+1-v,4D-v]$ | $x=v+t$ |
| $t$ of either sign | $v\in[1,3D]\cap[D+1-t,4D-t]$ | $x=v+t$ |

Every intersection contains at least $D$ integers. In the first row the endpoint intervals are $[1,D]$ and $[D,2D]$, and in the second row they occur in reverse order. In the third row at $t=-D$ the interval is $[2D+1,3D]$, and at $t=2D$ it is $[1,2D]$. To check the intermediate marks, write the intersection's width as the smaller upper endpoint minus the larger lower endpoint. This is the minimum of the four affine differences of an upper and a lower endpoint. Each difference is at least $D-1$ at both ends of the range of the known mark, so every difference satisfies that bound throughout. In particular a negative C vertex can receive further triangles.

After $i$ triangles there are $2i+1$ vertices. The known vertex has the third color, so at most $2i$ occupied marks lie in the two new colors. Each such mark rules out at most one choice of the free integer. The new $s$ is an affine function of that integer with nonzero slope in every row, including the root case. The $i$ previously used values of $s$ therefore exclude at most $i$ further choices. Since $i<e$, at least one allowed choice remains. This constructs all marks without any restriction on the depth of the core.

## Pairing positions

Write
$$
 p=4\lceil7e/4\rceil,\qquad r=3p+1,\qquad B=4r+2,\qquad S=3r+1.
$$
For any integer $a\ge0$, the following pairs partition the positions $[1,4a+2]$, with distinct differences $a+1,\ldots,3a+1$.
$$
 (y+1,3a+2-y)\quad(0\le y\le a),\qquad
 (a+1+z,4a+3-z)\quad(1\le z\le a).
$$
The starts fill $[1,2a+1]$. The ends fill the other half. The first differences run from $3a+1$ to $a+1$ by twos and the second from $3a$ to $a+2$ by twos. The latter group is empty at $a=0$. This is an extremal Langford pairing. Bubear and Hall give the same pattern for their parameters, and the range argument above checks it for all $a$. [Bubear and Hall, Theorem 3.6](https://bica.the-ica.org/Volumes/84/Reprints/BICA2018-24-Main-Reprint.pdf#page=10)

Use this block first at $a=r$, then at $a=p$ with positions shifted by $B$. After both place an ordinary Skolem sequence of order $p$, which exists because $p$ is a multiple of four. The three sets of gaps are $[r+1,S]$, $[p+1,r]$, and $[1,p]$. The positions partition $[1,2S]$. At a formal order $n\ge S$, a pair $(P,Q)$ gives an ordinary vane with labels $(0,n+P,n+Q)$. Before changing any vanes their differences are $[1,S]\cup(n+[1,2S])$.

## Replacing vanes with the prescribed triangles

For a core triangle with marks $x,v,t$, take the second-family pair in the first block at $z=s+1$. Since $s\le7D=21e\le r-1$, this is an allowed pair. Its end and gap are
$$
                     Q=B-s,\qquad j=3r-2s .
$$
Replace this vane by the triangle with labeled vertices
$$
                 2x,\qquad 3r-2v,\qquad n+B+t .
$$
Its differences are $j,n+Q-j,n+Q$. Indeed the first two labels differ by $3r-2x-2v=j>0$, while $(B+t)-2x=B-s$ and $(B+t)-(3r-2v)=B-3r+s=Q-j$. Thus the three edge differences of the original vane are preserved. Different core triangles use different vanes because their sums $s$ differ.

A positive C mark $t$ needs the high position $B+t$. This is the start of a first-family pair in the **second** block, since $1\le t\le2D\le p+1$. Its gap is $k=3p+3-2t$. If its end is $Q'$, change its ordinary vane to $(0,k,n+Q')$. This keeps the same three differences and frees $B+t$. Do this once per positive C vertex. A negative mark $t=-v$ needs position $B-v$. This is already the end of its own root triangle's selected pair, since $x=0$ there. Each later use of that negative mark refers to the same core vertex.

Here are all possible vertex collisions. A labels $2x$ are even and at most $8D$. B labels $3r-2v$ exceed $8D$ and exceed $r$, because $r\ge7D+1$. The helper labels $k$ are positive odd integers at most $r$, distinct for distinct $t$. All these low labels are at most $S$. The remaining high labels have the form $n+h$, $1\le h\le2S$. Each high slot used by a core vertex was freed by a specified replacement. Distinct C vertices use distinct slots. Every unchanged vane and every helper introduces vertices distinct from those in the core, apart from the shared root. The equality pattern of the core labels is therefore precisely that of its original vertices.

The resulting prefix has exactly $S$ triangles, and every triangle outside the prescribed core is a plain hub vane. Its vertices and all of its edge differences satisfy the symbolic prefix conditions. Its order is ordinary since $S=9p+4$ is divisible by four.

For $n\ge3S+1$, set the suffix length to $m=n-S$ and the defect to $S+1$. Here $m\ge2(S+1)-1$, which meets Simpson's perfect size condition and implies the hooked size condition $m(m-2(S+1)+1)+2\ge0$. The defect is odd and $m\equiv n\pmod4$ because $S\equiv0\pmod4$. The perfect residues are therefore $n\equiv0,1$, and the hooked residues are $n\equiv2,3$.

Append a vane $(0,n+2S+a,n+2S+b)$ for each suffix pair $(a,b)$. The new small differences $b-a$ fill $[S+1,n]$, the new high differences continue after $n+2S$, and the hooked case omits $3n$ and uses $3n+1$. This yields exactly the original rooted core with $n-e$ plain hub vanes. The bound follows from $p\le7e+3$.
$$
                  3S+1=27p+13\le189e+94\le378d+94 .
$$
Choosing $n=N$ proves the stated result. Equivalently, starting from any unlabelled rooted triangular cactus of order $q$, one may add any number of plain triangles at its chosen vertex that brings its total order to at least $\max(q,378d+94)$.

Earlier Langford-based results use a supplied labeling with the right distinguished vertex or pivot pattern. Here the assignments on the three colors build the required prefix for every rooted shape. The four- and five-triangle certificate tables give all-order results in those cases, including orders much smaller than this bound. [Dyer et al., Corollary 4.1](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=17) · [Alkasasbeh's thesis, Theorem 2.4.3](https://files01.core.ac.uk/download/491343147.pdf#page=66)

## Replay and formal scope

Run `python -S -B linear.py` from this directory. The replay checks every rooted incidence type through eight triangles by computing the changed symbolic slots and by constructing the full labels and checking the literal edge differences. Four larger controls exercise deep and branched cores and repeated use of a negative C vertex as a parent. A mixed core is completed and checked at final order 1,957. The replay implements Köhler's Skolem pairing from Dyer et al., Table 8, as arithmetic formulas in original code. The test instances and certificates were generated for this submission. [Python construction](linear.py) · [Replay record](verification.json) · [Dyer et al., Table 8](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=16)

The `CactusLinear` lemmas in the shared Lean entry cover the interval widths, injective conflict maps, finite choice argument, edge replacements, label separation, and threshold arithmetic. The written proof supplies the incidence-tree construction and the pairing-region assembly and invokes Simpson's existence theorem. [Shared Lean proof](../Extend.lean) · [Four- and five-triangle result](../README.md#four-or-five-triangles-away-from-a-hub)

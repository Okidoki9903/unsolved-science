# Near-graceful labelings for the other two residues

Here $t=k+2$ and $k=4m$ or $4m+1$. For $m\ge4$, retain two vanes per hub as a labeled copy of $G_2$ and construct the other $k$ vanes per hub in triples. Write $H=9k+7$. The desired edge differences are all integers through $H+13$, together with $H+15$.

## The seven initial triangles

In these two rows a negative entry $-b$ denotes the vertex label $H+b$, and every nonnegative entry denotes itself. The first triple gives the ordered hubs, and the six triples after it attach two vanes at each hub.

| $k$ | Central triangle | Six vanes |
|---|---|---|
| $4m$ | $(0,1,-5)$ | $(0,-7,-10)$, $(0,-11,-15)$, $(1,6,-14)$, $(1,7,-13)$, $(-5,2,-3)$, $(-5,3,-12)$ |
| $4m+1$ | $(0,1,-6)$ | $(0,4,-12)$, $(0,-9,-15)$, $(1,6,-8)$, $(1,-11,-14)$, $(-6,2,-13)$, $(-6,3,5)$ |

Taking the three differences in each of the seven triples gives $1,\ldots,7$ and $H+1,\ldots,H+13,H+15$. Thus the additional vanes must account for the contiguous interval $[8,H]$.

## The additional vanes

Use a list of ordered pairs $(p,q)$ that partitions $1,\ldots,2k$ and has the gaps $3,\ldots,k+2$. This is a Langford sequence of defect three. The verifier includes explicit pair formulas for both residues, with four indexed rows and nine single pairs. Its universal checks include completeness of both the positions and the gaps. The formulas were obtained by rearranging finitely many pairs at the boundaries and middle of the ordinary Skolem formulas used in the graceful case. [Explicit rows, function `langford`](near.py) · [Classical Langford existence results](https://doi.org/10.1016/0012-365X(83)90008-0)

Let $c_j$ be the decoded hub labels of the initial triangle and take signs $+1,+1,-1$. For each pair use the [three-vane construction](README.md#tripling-the-edge-differences) with $X_j=3(k+2+p)+a_j$ and $Y_j=3(k+2+q)+b_j$. Its three small differences fill $8,\ldots,3k+7$ over all pairs. Its two position differences per vane fill $3k+8,\ldots,9k+7$. Together these exactly fill $[8,H]$. The hull of the vertex labels is $[0,H+15]$.

The rule numbers below correspond to the 13 rows in the listed order in `langford`. To decode them independently, list all ordered pairs of distinct permutations $a,b$ of $(-1,0,1)$ in lexicographic order, with $a$ first and $b$ second. Retain the pairs for which $b-a$ is a permutation of $(-1,0,1)$. For each retained pair list the eight binary triples $h$ in lexicographic order. Number the resulting rules starting at zero.

| $k$ | Rules for the four indexed rows | Rules for the nine single pairs |
|---|---|---|
| $4m$ | $45,42,27,86$ | $86,86,24,54,36,50,55,54,90$ |
| $4m+1$ | $90,92,19,38$ | $38,6,38,34,93,0,0,0,0$ |

The resulting private labels and the 15 distinct initial labels form a single list of integer affine expressions in $m$ and the row index. The [integer interval argument](README.md#checking-every-order) proves that all lie in $[0,H+15]$ and no two distinct vertices share a label, for every $m\ge4$. There are $3k$ new vanes, one at each hub for each pair. This establishes the graph structure and finishes the construction.

The remaining $t=2,3,6,7,10,11,14,15$ have literal integer label lists. The verifier counts the vanes at each hub, tests that all their other vertices are private, checks vertex bounds, and counts every edge difference. [Finite labels](near_small.json)

Run `python -I -O -B near.py` beside `proof.py` and `near_small.json` for the complete exact replay with the Python standard library. The arithmetic statements are also in the combined Lean bundle. [Lean arithmetic](Arithmetic.lean) · [Generation instructions](README.md#checking-every-order)

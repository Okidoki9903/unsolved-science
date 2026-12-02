# Adding fans at three prescribed vertices

Let a triangular cactus have $e\ge1$ triangles and three distinct marked vertices. Attach any numbers of bare triangles at those vertices, each time introducing two private vertices. If the resulting order $n$ satisfies

$$ n\ge22491e+12637, $$

then the cactus has the graceful or near-graceful labeling prescribed by Rosa. The mark receiving the largest added fan can have label zero. In the final cactus, if $d$ triangles contain none of the three marked vertices, the sufficient bound becomes $n\ge44982d+102601$.

## Protecting the core

Write $a\ge b\ge c\ge0$ for the added fan sizes, in order at $o,v,w$. If $b<2$, at most $e+2$ triangles of the final graph miss $o$, so the one-hub theorem applies at the stated bound. Otherwise give $o$ color A and $v$ color C. A proper coloring of the vertex path between $o$ and $v$ with these endpoints exists. For odd length start with the color sequence A,C, and for even length start with A,B,C. Insert A,B,A excursions to obtain the required length. Each path triangle gets its missing color, and the remaining branches can be colored outward. This leaves $w$ free to have any color. [Linear seed construction](../linear/README.md)

Apply the linear construction to all $e$ original triangles with this coloring. It gives an ordinary affine seed of order $S=9p+4$, with $p=4\lceil7e/4\rceil$, so $4\mid S$ and $S\le63e+31$. There are $S-e$ bare triangles at $o$. At affine parameter $H\ge S$, the low labels are in $[0,S]$ and the high labels have form $H+i$ with $1\le i\le2S$. Its edge differences are $[1,S]\cup(H+[1,2S])$. The label of $v$ is $H+U$, where $S<U\le2S$. If $w$ has color C as well, its high offset $V$ satisfies the same bounds and $|U-V|\le9e\le S$ because all C marks are in $[-3e,6e]$.

Choose $R\in[3S+1,3S+4]$ with $R\equiv n\pmod4$. Enlarge the seed at $o$ with a Langford pairing of defect $S+1$ and order $R-S$, ordinary when $n\equiv0,1\pmod4$ and hooked otherwise. Its order is at least $2S+1$, has the correct residue, and meets both size requirements. Shift its slots by $2S$ and write every new triangle as $(0,H+2S+x,H+2S+y)$. The resulting pairing uses all high slots in

$$ P_R=[1,2R-1]\cup\{2R+\epsilon\}, $$

where $\epsilon=0,1$ in the ordinary and hooked cases. The enlarged seed has spectrum $[1,R]\cup(H+P_R)$, with $R-e$ petals at $o$. Take $H=3n-2R$. The prepared seed is fixed in the remainder of the construction. [Simpson's Langford existence theorem](https://doi.org/10.1016/0012-365X(83)90008-0)

## Completing the middle differences

Assume $n\ge119R+1094$. Take the unique multiple of four $s$ in $[4R+12,4R+47]$ with $5s\equiv n-4\pmod9$. The two congruences specify one residue modulo 36. Define

$$
r=(n-1-2s)/3,\quad B=2r+s+1,\quad M=2B,\quad
D=R+s+1,\quad K=r+s-R,\quad j=(n-4-5s-9R)/9 .
$$

Reduction of the defining congruence modulo 3 gives $3\mid n-1-2s$, and reduction modulo 9 gives the integral numerator for $j$. Substituting their definitions gives $K=3j+2D-1$. The bound implies $n\ge8s+13$, so $r\ge2s+4$, and also gives $j\ge2D-1$. In fact $n\ge27R+23s+13$, which is precisely the latter inequality. Since $r\equiv1-R\pmod4$, we have $K\equiv1-2R\pmod4$. The identity for $K$ then gives $j\equiv0\pmod4$, so an ordinary Langford pairing of order $j$ and defect $D$ exists.

The smaller slots $x=1,\ldots,2r+1$ of a reversed extremal Langford block have partners $n+1-x$ for $x\le r$ and $5r+3-x+2s$ for $x>r$. Their larger slots partition $[2r+2+2s,4r+2+2s]$, and their gaps are $[r+2s+1,n]$. Fill the vacant middle $2s$ slots with an ordinary Langford pairing of order $s$ and defect $R+1$. It exists because $4\mid s$ and $s\ge2R+1$. Together the pairs make a front of $B$ triangles on slots $[1,M]$. [Extremal pairing pattern, Bubear and Hall, Theorem 3.6](https://bica.the-ica.org/Volumes/84/Reprints/BICA2018-24-Main-Reprint.pdf#page=10)

After the front use the pairing of order $j$ and defect $D$, followed by an extremal block with parameter $A=D+j-1$. On local starts $x=1,\ldots,2A+1$, the latter uses partners $3A+3-x$ for $x\le A+1$ and $5A+4-x$ otherwise. The larger slots occur once and the two parities give precisely the gaps $[A+1,3A+1]$. Thus the suffix of $K=j+2A+1$ pairs has gaps $[D,r+2s]$. The front and suffix together use each slot in $[1,2(n-R)]$ and each gap in $[R+1,n]$. Initially put their triangles $(0,n+x,n+y)$ at $o$. They add precisely the differences $[R+1,H]$ missing from the protected seed.

Any of these triangles can be reflected to $v$ by the map $z\mapsto H+U-z$. Its outside labels lie in $[U,2(n-R)+U-1]$, strictly above the old low band and below $H$. A stationary new outer label lies in $[n+1,H]$. A stationary and a reflected outer label can coincide only when their slots sum to $n-2R+U$. Since $M+1>n$, this equation is impossible if either slot comes from the suffix. If $w$ has a high label $H+V$, the same range and complement statements apply to reflection there.

## Moving front components

Let $t=2R-U+1$. Then $1\le t\le r$ and $s\ge2t+6$, since $U>S$ and $s\ge4R+12$. Join the two front-pair owners of complementary slots summing to $n+1-t$, dropping edges from a pair to itself. A union of components can be reflected to $v$ with no collisions.

The larger slot $n+1-x$ from $x\le r$ has complement $x-t$ when positive. This forms $t$ chains, ending at $r-t+1,\ldots,r$. The other larger slots have no positive complements. The $2s$ middle slots have distinct complements $r-t+1,\ldots,r+2s-t$ among the smaller slots. If $z$ middle pairs join two chain ends, then $t-2z$ join one chain end and one further smaller row. The other $s-t+z$ middle pairs make components of size three. Any remaining smaller rows pair by the complement involution, producing size-two components and at most one singleton. Their number of vertices is $r-2s+t+1$.

The components disjoint from the chains have total size $L=r+s-2t+1+3z\ge r+7$. They include at least two size-two components and one size-three component. The weights $2,2,3$ realize sizes $\{0\}\cup[2,5]\cup\{7\}$. If the current total is $l$ and its attainable sizes include $\{0\}\cup[2,l-2]\cup\{l\}$, adding any weight in $[2,l-3]$ preserves the corresponding property. The central intervals overlap or are consecutive after the addition. A singleton, if present, fills the two omitted sizes. Thus the chain-free total has the stated property. Each component meeting a chain has size between 2 and $r+2\le L-3$, so adding those components gives every front count from 2 to $B-2$, as well as 0 and $B$.

## Assigning the two smaller fans

We have $a\ge(n-e)/3\ge R-e$, so the fixed root petals fit. Also $b\le(n-e)/2\le B-2$ and $c\le(n-e)/3$. The suffix has room since

$$ K-c \ge (s+e-1)/3-R \ge S+4. $$

**If $w$ is high**, reflect $b$ front triangles to $v$. Reflect $c$ suffix triangles to $w$, excluding owners of the first $|U-V|$ suffix slots. Reflected endpoints at the different hubs could coincide only when their slot difference equals the difference of their offsets. The excluded boundary slots prevent this, and $|U-V|\le S$ ensures enough suffix choices.

**If $w$ is low**, write $W\in[1,S]$ for its fixed label. Translate the $c$ selected suffix triangles by $+W$, choosing pairs with neither slot among the last $W$. Their outer labels stay between $n+1$ and $H$, clear of the seed. Let $X$ denote their selected slots, and force the owners of $(X+W)\setminus X$ to reflect to $v$. There can be no collision with a stationary triangle after those moves. A translated outer label from slot $x$ and a reflected label from slot $y$ could coincide only if $x+y+W=n-2R+U$. This is impossible since $x>M>n$. These facts also allow any other unselected suffix pairs to reflect to $v$ if desired.

There is a choice with at most $4W$ forced owners for every $c\le K-W$. In the extremal part of the suffix, exactly $W$ rows are forbidden. They are consecutive starts in the second family, since the last $W$ positions are its largest partner slots. Put $Q=2A+1-W$. For $c\le Q$, take the first $c$ eligible rows in increasing start order. For $c>Q$, take the whole head of $j$ pairs and the first $c-j$ eligible rows. The two ranges fit since $j\le Q+1$, which follows from $A=D+j-1$ and $D>W$. The selected slots are a union of at most four integer intervals. In each of the two extremal families, the selected starts make one interval and so do their partners. If the head is selected, its slots touch the initial interval of starts unless that interval is empty. Translation by $W$ therefore puts at most $4W$ slots outside $X$.

If $2\le c\le4W$, a smaller bound follows by selecting short runs entirely in the first family. For each $i=1,\ldots,W$, use consecutive rows among starts $i+W,i+2W,i+3W,i+4W$. The adjacent rows $i$ and $i+5W$ are still in this family because $A+1=D+j\ge6W$. A translated row with start $x$ has shifted slots in rows $x-W$ and $x+W$, so a consecutive run forces at most two outside owners. Choose a run of length 0, 2, 3 or 4 in each progression. Sums of $W$ such lengths include 0 and every integer from 2 through $4W$, by induction adding $\{0,2,3,4\}$. This yields at most $c$ forced owners. A single selected row forces at most two. For $c=0$ there are no forced owners.

For $b\ge4W+2$, use the general choice with $h\le4W$ forced owners and reflect $b-h\in[2,B-2]$ front triangles. For $2\le b\le4W+1$, the short-run bound gives $h\le b$ when $c\le4W$. If $c>4W$, the general bound still gives $h\le4W<c\le b$. When $b-h\ge2$, use that front count, and when it is zero, use none. When $b-h=1$, reflect one extra suffix triangle. A spare exists because $K\ge8D-4>8W+1\ge c+h$.

Everything still at zero forms the required number of root petals. All three kinds of new private labels have been checked for collisions, the three hubs retain their prescribed incidences, and the transformations preserve the individual edge differences. Since $R\le3S+4$, $n\ge357S+1570$ suffices for the common construction. Using $S\le63e+31$ gives the claimed bound $22491e+12637$.

## Counting the core from three marks

In the final cactus remove each bare triangle with exactly one marked vertex and two private unmarked vertices. The remaining tree of block–vertex incidences still contains all three marks. Mark a remaining block as dark if it misses all three vertices, so there are $d$ dark blocks. Remove the three marked vertices from the incidence tree and contract each resulting connected component to a point. A component meeting $q$ marks before removal is joined to them by exactly $q$ edges, each to a different mark. The contracted graph is a tree, so over its components $\sum(q-1)=2$.

A component with $q=1$ has at most one block containing a mark. If it has such a block, it has a dark block as well, since otherwise that marked block would have been removed as bare. A component with $q\ge2$ has at most $q$ marked blocks. Thus the total excess of marked blocks over dark blocks is at most $\sum_{q\ge2}q\le4$. The retained core therefore has $e\le2d+4$. The original graph is obtained by attaching the three deleted fans to it, and substitution gives $n\ge44982d+102601$.

## Replay

Run these standard-library checks from this directory.

~~~sh
python -I -B check_high.py
python -I -B check_local.py
python -I -B check_mixed.py
~~~

The high-label control constructs 60 full graphs with protected cores and two high marks. The slot checks cover 216 choices of the common residue parameters, 62 pairing-and-shift instances, 4,024 prefix selections, and 358 short-run selections. The mixed check constructs 44 full graphs at orders 6,021, 6,410, 6,799 and 7,188, using the common parameters and a two-block protected core. At each order it tests the case that needs one extra suffix reflection and verifies that leaving a forced owner stationary creates a collision. It also checks the three-mark pruning inequality for 9,376 ordered core histories and choices of three marks. [High-label check](check_high.py) · [Slot check](check_local.py) · [Mixed check](check_mixed.py) · [Literal pairing inputs](mixed-witnesses.json) · [Exact replay record](verification.json)

The `CactusThree` namespace checks the residue witness, the head length and parity, suffix and lane capacity, translated label ranges and the two thresholds. The written proof supplies the decomposition into front components, the slot selections and the graph arguments. [Lean arithmetic](../Extend.lean)

# Windmills with any number of independent pendant triangles

**Theorem.** Let $n\ge1$ and $0\le d\le\lfloor n/2\rfloor$. Start with a windmill of $n-d$ triangles sharing a hub, and attach one pendant triangle to a non-hub vertex on each of $d$ different vanes. The resulting cactus has $n$ triangles, $n-2d$ bare vanes, $2n+1$ vertices, and $3n$ edges. It has a graceful labeling for $n\equiv0,1\pmod4$ and a strict near-graceful labeling for $n\equiv2,3\pmod4$. The hub has label zero. With $q=3n$, the respective sets of edge differences are $[1,q]$ and $[1,q-1]\cup\{q+1\}$. Every nonzero vertex label belongs to the corresponding set, so the strict labeling omits $q$ from its vertex labels as well.

For each fixed $n$, one partition of the edge differences into $n$ three-element sets works for every $d$. What varies with $d$ is the placement of these triples as labeled triangles and their incidences. Here and below $[a,b]$ denotes an integer interval, empty if $a>b$.

The fully decorated even windmill is the case $d=n/2$. The two- and three-pendant results of Dyer, Payne, Shalaby and Wicks and of Alkasasbeh, Dyer and Shalaby allow other attachment patterns at those counts. The latter paper also treats a class with four pendants at sufficiently large order. Here the number of pendants is unrestricted within $2d\le n$, with one pendant allowed on each selected vane. [Fully decorated even windmills](../equal-arms/README.md) · [Dyer et al. (2012)](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=4) · [Alkasasbeh et al., Theorems 4.1–4.2](https://arxiv.org/pdf/2006.16396#page=26)

## Moving a triangle to the hub

A decorated vane is represented by four distinct nonzero marks $(h,j,x,y)$, giving the two triangles $(0,h,j)$ and $(j,x,y)$. A bare vane is represented by $(0,h,j)$. Start with a labeling at maximum decoration. Its triangles partition the target edge differences. Choose the decorated vanes to retain, and put their nonzero marks and the tips of any existing bare vanes in a set $U$.

For a triangle in a discarded decorated vane, write its three positive differences as $\{a,b,c\}$ with $a+b=c$. Its largest difference $c$ is the sum of the two smaller differences because they come from three points on an integer line. If $c\notin U$ and at least one of $a,b$ is outside $U$, replace the triangle by $(0,u,c)$, where $u$ is either available smaller difference. This preserves the triangle's triple since $c-u$ is the other smaller difference. The new nonzero labels belong to that triple. The triples are pairwise disjoint, so new labels chosen for distinct triangles cannot collide. Each discarded decorated vane thus gives two bare vanes, and all nonzero labels still belong to the target set.

This also proves that all decorated vanes in any group can be discarded together if its only surviving marks belong to existing bare vanes in that group. The tips of a bare vane are its two differences from zero, so they are absent from every other triangle's triple. Groups can be handled independently whenever their difference sets are disjoint and their original nonzero vertex labels belong to their respective difference sets.

## A six-arm group with every possible count

For each $L\ge5$, choose $L$ four-mark rulers whose positive pairwise differences together are $[3,6L+2]$, each once. This is a regular perfect system of difference sets with parameters $(L,4,3)$. For one ruler with successive gaps $a,b,c$, put $A=6a$, $B=6b$, $C=6c$, $D=A+B$, $E=B+C$, and $F=A+B+C$. Its six scaled distances $A,B,C,D,E,F$ are distinct multiples of six. [Liu, Feng, Wang and Zhang, Theorem 1.6](https://arxiv.org/pdf/2510.20446#page=4)

Use the six decorated vanes below for an even order. The next two columns list their two difference triples, with the largest entry written last. All marks and all edge forms belong to the six bands $V+[-3,2]$, one for each $V\in\{A,B,C,D,E,F\}$. The edge forms exhaust those bands and the 24 nonzero vertex forms are distinct.

| Arm | $(h,j,x,y)$ | Hub differences | Pendant differences |
|---|---|---|---|
| 1 | $A+1,F-1,C+2,E$ | $A+1,E-2,F-1$ | $A-1,B-2,D-3$ |
| 2 | $C-1,F+1,A,D-1$ | $C-1,D+2,F+1$ | $C+2,B-1,E+1$ |
| 3 | $C-2,F-2,C,E+1$ | $C-2,D,F-2$ | $A-3,B+1,D-2$ |
| 4 | $D+1,F+2,A+2,D+2$ | $D+1,C+1,F+2$ | $C,B,E$ |
| 5 | $E+2,F,C+1,E-2$ | $E+2,A-2,F$ | $A+2,B-3,D-1$ |
| 6 | $E-3,F-3,A-2,D$ | $E-3,A,F-3$ | $C-3,B+2,E-1$ |

For an odd order negate every offset, including the offsets in the difference columns. This replaces each band by $V+[-2,3]$. The identities still hold because changing the sign of the constant term commutes with addition and subtraction of the forms, and each displayed gap remains positive. In either table different forms give different values within the bands because the bases are distinct multiples of six and the offsets span six consecutive integers. Bands from different rulers are disjoint because every ruler distance occurs once.

In either version, the following choices pass the test against $U$ above. They can be read directly from the mark and difference columns. Reflection preserves all the comparisons for equality and all the additive identities. The checker enumerates all 64 subsets separately for each version.

| Number to retain | Arm numbers to retain |
|---|---|
| 0 | none |
| 1 | 4 |
| 2 | 1, 4 |
| 3 | 1, 4, 5 |
| 4 | 1, 2, 4, 5 |
| 5 | 1, 2, 3, 4, 5 |
| 6 | 1, 2, 3, 4, 5, 6 |

## Starting labels at every large order

Every $n\ge64$ has a unique representation $n=12L+v$ with $L\ge5$ and $4\le v\le15$. The six-arm groups first cover $[15,36L+14]$ for even $n$ and $[16,36L+15]$ for odd $n$. Let $M$ denote the upper endpoint of the appropriate interval. The maximum ruler is the unique one with $F=36L+12$. Complete the initial groups as follows. In the three replacement rows, the exceptional group takes the place of the six arms on the maximum ruler. In the other rows it is an additional group. The extra low differences are $[1,14]$ for every even row and $[1,15]$ for every odd row.

| $v$ | Change | Exceptional decorated vanes | Exceptional bare vanes | Other changes to the initial differences |
|---|---|---:|---:|---|
| 4 | replace | 8 | 0 | remove $M-1,M$ |
| 5 | add | 2 | 1 | none |
| 6 | add | 3 | 0 | add $M+[1,3]$ and $M+5$ |
| 7 | replace | 9 | 1 | add $M+[1,5]$ and $M+7$ |
| 8 | replace | 10 | 0 | add $M+[1,10]$ |
| 9 | add | 4 | 1 | add $M+[1,12]$ |
| 10 | add | 5 | 0 | add $M+[1,15]$ and $M+17$ |
| 11 | add | 5 | 1 | add $M+[1,17]$ and $M+19$ |
| 12 | add | 6 | 0 | add $M+[1,22]$ |
| 13 | add | 6 | 1 | add $M+[1,24]$ |
| 14 | add | 7 | 0 | add $M+[1,27]$ and $M+29$ |
| 15 | add | 7 | 1 | add $M+[1,29]$ and $M+31$ |

The even rows are the tables and four caps of the fully decorated construction. The six odd rows are given explicitly at the top of the checker. In the odd replacement row, the extra high forms use $F+4,F+5,F+6,F+7,F+8,F+10$, which are exactly the listed additions because $M=F+3$. The four odd cap certificates for $v=5,9,11,13$ use low integer marks or marks $M+t$ with positive integer $t$. The $v=15$ cap uses the same form. For caps, subtraction within one band gives a constant difference. Subtracting a low mark from a high mark gives $M$ plus a constant. The checker verifies the sign of each edge form uniformly at $M\ge194$ for even caps and $M\ge195$ for odd caps, by choosing the sign with nonnegative variable coefficient and positive value at the lower bound. It uses the same rule with $A,B,C\ge18$ for the ruler tables. In particular, the odd caps are identities for all relevant $M$. The smallest value used for an odd cap is $195$. [Even tables and caps](../equal-arms/README.md) · [Odd tables and coefficient checks](check.py)

For every exception the local nonzero marks are distinct symbolic forms in its own difference set, as checked alongside the edge identities. These forms remain distinct after substitution. Each symbol band is disjoint from every other ruler band. All low additions are below the first band, and all upper additions are above the last band. The two deleted differences at $v=4$ belong to the maximum ruler's band. Thus no marks collide across groups. Comparing the final endpoints with $q=36L+3v$ gives exactly $[1,q]$ for $v\equiv0,1\pmod4$ and $[1,q-1]\cup\{q+1\}$ for $v\equiv2,3\pmod4$. The strict hole $q$ is absent from the label bands as well. The groups have $6L+\lfloor v/2\rfloor=\lfloor n/2\rfloor$ decorated vanes and $n\bmod2$ bare vanes. Fix this labeling's partition for this $n$.

## Covering the full range

There are $s$ regular groups, where $s=L-1$ for a replacement and $s=L$ otherwise. The exceptional group has $e$ decorated vanes. By selecting independently in the regular groups we can retain every number in $[0,6s]$. In the exceptional group either retain all $e$ decorated vanes or discard all of them, keeping the existing bare vane where present. The possible totals cover $[0,6s]\cup[e,e+6s]$. We have $s\ge4$ and $e\le10$, so these intervals overlap and end at $6s+e=\lfloor n/2\rfloor$. Each choice uses the same triple for every triangle of the starting partition.

## Orders 1 through 63

The even starting labels are supplied by the fully decorated construction at orders $2,4,\ldots,62$. The odd file supplies one starting labeling at every odd order $1,3,\ldots,63$. In each record the starting arms have a fixed order. The retain choices are hexadecimal bit masks, with bit zero selecting the first arm. Mask position $d$ gives the subset for $d$ pendants. The checker instantiates all 527 even and 528 odd cases and compares the partition of edge differences on each labeled triangle against that order's starting partition. [Even starting labels](../equal-arms/README.md#the-remaining-finite-orders) · [Even retain masks](even-retain.json) · [Odd labels and masks](odd-small.json)

## Replay

Use Python 3.10 or newer. Run this command from this directory with the fully decorated proof in the sibling directory named equal-arms.

~~~sh
python -I -B check.py
~~~

Use the optional argument **--equal-arms PATH** when the supporting directory is elsewhere. The checker uses the standard library. It verifies the affine identities and sign bounds, the local retain choices, and the 1,055 finite small-order cases. Using the first five-ruler fixture, it also reconstructs and checks every pendant count at each order from 64 through 75, for 426 more labeled graphs. Each literal check reads the attachment pattern from adjacency, verifies injectivity and the allowed labels, compares every edge difference with the target spectrum, and requires the fixed partition of triangle differences. The unbounded conclusion follows from the ruler theorem, the coefficient identities, and the interval argument. [Checker](check.py) · [Recorded output](replay.json)

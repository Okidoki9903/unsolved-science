# A triangle attached at a prescribed private vertex in hooked orders

Start with a triangular snake on $n-1$ triangles. At a chosen triangle, take a vertex belonging to that triangle alone and attach one new triangle there. Number the triangles of the snake starting from zero. Reversing the snake identifies site $i$ with $n-2-i$, so the sites to check are precisely $0,\ldots,\lfloor n/2\rfloor-1$. The private vertices of an end triangle are interchangeable by a graph automorphism. Every resulting cactus has maximum degree four.

For **every $n\equiv2$ or $3\pmod4$ and every site**, the resulting graph has an almost-graceful labeling with labels in $[0,3n+1]\setminus\{3n\}$ and differences $[1,3n-1]\cup\{3n+1\}$. The schedule covers every $m\ge120$ in $n=4m+2$ and every $s\ge120$ in $n=4s-1$. A finite direct construction covers the smaller orders. Together with the two ordinary constructions this covers a single private-vertex attachment at every order $n\ge2$. [Ordinary residue zero](ZERO.md) · [Ordinary residue one](ONE.md)

## Pairing and intervals

A hooked pairing of order $n$ partitions $[1,2n-1]\cup\{2n+1\}$ into pairs $(p,q)$ whose gaps $g=q-p$ run through $[1,n]$. A row with width $w=n+q$ and gap $g$ contributes differences $g,w-g,w$. The rows use Hilton's pairing for $n=4m+2$ and O'Keefe's pairing for $n=4s-1$. Some sites at $n=4m+2$ use the alternative O'Keefe pair table. The arithmetic replay also independently checks the pairing definition by testing bounds, distinct gaps, and position injectivity. [Hilton, 1969](https://doi.org/10.7146/math.scand.a-10931) · [Hilton's table, reproduced by Alkasasbeh et al.](https://combinatorialpress.com/article/ars/graceful-labellings-of-variable-windmills-using-skolem-type-sequences.pdf#page=20) · [O'Keefe, 1961](https://doi.org/10.7146/math.scand.a-10624) · [Reprinted O'Keefe pairing for $4s-1$](https://jims-a.org/index.php/jimsa/article/download/216/pdf#page=3) · [Reprinted O'Keefe pairing for $4m+2$](https://pure.royalholloway.ac.uk/files/41150489/sts_sequencing_final.pdf#page=21)

Hold back the designated row of the decreasing-width table as the pendant. The remaining rows are the snake. The first interval is $[0,3n+1]$, and at each step move one endpoint inward to obtain the next width. Move the right and left endpoints alternately, starting on the right. Strict shrinkage makes each new endpoint fresh. A point shared by consecutive intervals is replaced at the next step, so any two different intervals' endpoint sets are disjoint unless they are consecutive. For width $w$, gap $g$, and interval $[L,R]$, either $L+g$ or $R-g$ gives the required differences. Call the candidates the tips.

The $n-1$ snake rows and their tips use strictly interior points for the third vertex. At the selected site the recipe uses a specified tip as the anchor. Translate $\{0,g,w\}$ or $\{0,w-g,w\}$ of the omitted row so that its specified point is the anchor. Insist that all three pendant labels avoid the interval endpoints, and that its two new labels avoid every other selected tip. The anchor then belongs to exactly one snake triangle. The resulting literal edges have the specified spectrum because each row of the hooked pairing was used once.

## Reading the schedule

For each record the order parameter is `first + period*t` for an arbitrary integer `t >= 0`. For residue `2` it is $m$, and for residue `3` it is $s$, with $n=4s-1$. Each section of the schedule has ten fields.

```text
site parity, first start, start step, first end, end step,
first omitted row, omitted-row step, flags, reflected, placement
```

The site interval includes both ends and runs by twos. Row numbers start at zero before omitting the pendant. A reflected site uses the row $n-2-i$ in the snake. The flags determine the fixed tip side, where `1` selects $L+g$. They are ordered as in the source table. For Hilton the flags are A,C,F,late. For the even O'Keefe schedule they are A,C,E,F,late. For $4s-1$ they are A,H,F,C,late. The other rows are flexible. Placement `0` through `11` specifies the first or second tip, the first or second three-point pendant pattern, and which of its three points is translated to the anchor.

The arithmetic checker independently expresses the interval endpoints using integer division. Begin with $L_i=\lfloor i/2\rfloor$ and $R_i=3n+1-\lceil i/2\rceil$. This assigns a unit movement at every step. Add the excess of each nonunit decrease on the side indicated by the actual core index. Removing row $j$ assigns one additional unit at core index $j$, and all original decrease events with index greater than $j$ move to the preceding core index. This convention puts both neighboring decreases on the same side when they merge. The checker proves the width, the endpoint bounds, and strict alternation directly for every valid index.

## Exact arithmetic and literal replays

At a fixed site, the arithmetic checks prove that fixed tips are distinct and avoid interval endpoints and the forbidden label. They also prove that the pendant labels avoid those fixed tips and endpoints, satisfy the label bounds, and omit $3n$. The host row is omitted from the fixed tip checks. The candidate sets of all other flexible rows are pairwise disjoint. For each flexible row, at least one candidate avoids the fixed tips, endpoints, pendant, and forbidden label. Choosing any such candidate for each row therefore gives an injective assignment.

Each arithmetic assertion is checked by trying to find a counterexample in linear integer arithmetic. The variables include the unbounded progression parameter, the designated site, and arbitrary row indices. The last query for each progression checks every site against the listed sections. The literal replay builds the endpoints by successive integer updates, independently of the symbolic endpoint formula, and scores the degrees, block intersections, hook, label range, and every edge difference.

```sh
python -I -B hooked-proof.py
python -I -B hooked-verify.py
python -I -B hooked-verify.py --finite-through 479
```

The arithmetic replay returned `unsat` for all 1,861 counterexample queries over 301 sections of 24 progressions, using `z3-solver` 4.13.3. The two literal commands require only the standard library. The scheduled replay built 21,132 graphs across three parameter values in each progression. The finite replay built 14,400 graphs for each residue through order 479. Both verified every designated site in their ranges. [Arithmetic checker](hooked-proof.py) · [Schedule](hooked-schedule.json) · [Literal verifier](hooked-verify.py) · [Replay record](../verification.json)

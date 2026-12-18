# Three prescribed joint attachments at order $4s-1$

Start with a triangular snake on $4s-4$ triangles, where $s\ge2$. Add three triangles at any multiset of its joints. A joint can be chosen twice or three times. The final graph has an almost graceful labeling on $[0,12s-2]\setminus\{12s-3\}$, with each difference in $[1,12s-4]\cup\{12s-2\}$ used once. At $s=1$ the starting snake has no such joints.

For $2\le s\le7$, the literal checker builds and scores all 2,366 reflection classes. There are 1,716 with three distinct sites and 650 with a repeated site. It uses the same O'Keefe and Hilton row tables and graph scorer as the two-attachment proof. For $s\ge8$, the table contains 124 exact recipe cases. The constructions below use the O'Keefe pairing. [Small checker](small.py) · [Companion two-attachment proof and source tables](../two-near-three/README.md) · [O'Keefe's pairing, 1961](https://doi.org/10.7146/math.scand.a-10624)

## The prescribed endpoint word

Number the joints from 0 to $J=4s-6$ and write the chosen sites as $a\le b\le c$. The word gives left and right endpoint moves. The unmodified snake has alternating moves beginning with R. For each extra triangle at a joint, repeat the move in that joint's run once. Thus a run of $h$ equal moves means the joint belongs to $h+1$ blocks. The three repeated move indices are $r=a+1$, $t=b+2$ and $v=c+3$, and are strictly increasing even for coincident sites. Equivalently, start with $M=4s-2$ alternating moves and switch the letters on $[r,t)$ and $[v,M)$.

For a prefix of length $i$, its left count is $\lfloor i/2\rfloor$ plus one contribution for each switched interval. A contribution is zero if the part of the interval in the prefix has even length, and otherwise is $+1$ or $-1$ according as the interval starts at an even or odd index. Reflection maps the repeated indices to $(M-v,M-t,M-r)$ and gives an isomorphic graph.

## Choosing the labels

Use the decreasing widths of the O'Keefe rows A, B, H, F, the regular late rows and C. For each row, an interval $[L,R]$ of its width and either tip $L+g$ or $R-g$ give the required three differences, where $g$ is the row's gap. The first move is right: the width drops by two, so the skipped label is the hook $12s-3$. In the large move after H and the final move to C, any additional width decrease is charged to its selected side.

In the one-graft layouts, one of F or C may be withheld, then appended to the last retained block. Its three labels are a translation of $\{0,g,w\}$ or $\{0,w-g,w\}$ for its gap $g$ and width $w$. A repeated final move uses the last shared rail label as the anchor. A change of side uses the other rail or the last block's pinned private tip. The two new labels are reserved before picking all other tips. [Shared single-graft arithmetic](../two-near-three/arithmetic.py)

In the two-graft layout, withhold both F and C. The chosen direction must start at a prescribed endpoint joint, so the first two moves are `RR`. Place one withheld row before A using the labels $(0,g,w)$ or $(0,w-g,w)$. Place the other after the last late row by the same rule as for a single graft. Nest the retained rows with the prescribed move word after dropping its first and last letters. Its first move shares zero as required. If the original left count before move $i$ is $L(i)$, the retained word's count before move $i$ is $L(i+1)$ because the discarded first letter is R. [Both layouts and their checks](layouts.py)

For all these layouts the number of left moves differs by at most three from ordinary alternation. The two switches contribute at most two units, and the two-graft shift adds at most one. Measure the left endpoint by this count plus any extra distance from a large width drop. The left tips of the B rows strictly decrease from $4s-4$, and their right tips strictly increase from $8s$. Each late tip stream is also strict, with the right tip exceeding the left by three in the first late row. The first and last late widths and gaps are $(8s-3,4s-3)$ and $(6s+1,3)$. Their alternating left counts are $s$ and $2s-2$. If the large move after H shrinks the left endpoint, it adds $2s-1$ extra units to the left count, or $2s$ when F is withheld. The late left tips then lie in $[4s-3,7s]$. If the large move shrinks the right endpoint, the late right tips lie in $[5s-3,8s-1]$. In the first case both left streams are safe, and in the second case both right streams are safe. A safe tip avoids both possibilities in the other row family. Within each family both tip streams are already disjoint.

Choose each safe tip whenever it is available. Failure occurs exactly when a row has both tips blocked by rails or reserved labels, or when one B row and one late row are forced to the same unsafe tip. Fixed labels must be distinct, in range and clear of the rails and hook. The symbolic arithmetic checks those conditions. In stretches of unit width changes the left and right rail labels each form an integer interval, so rail membership requires only a fixed number of interval tests. The independent literal test assembles the actual graph, checks every difference, and recovers the run lengths from intersections of consecutive triangles.

## Coverage and replay

The table uses the residue of $s$ modulo three and the three repeat parities. The main domains and case counts are as follows. Reflection is allowed in every row.

| Sites | Number of cases |
|---|---:|
| Three in $[2s-1,J-1]$ | 24 |
| One in $[1,2s-5]$ and two in $[2s-1,J-1]$ | 24 |
| A central first site $a\in\{2s-4,2s-3,2s-2\}$ | 26 |
| A central middle site between the two outer intervals | 24 |
| Both endpoint joints, with $b\ge2s-3$ after reflection | 6 |
| Just the first endpoint joint, allowing repeats there | 20 |

The central-first domain has two parity cases split by the precise value of $a$. In the last domain, four parity classes are split by which of $[0,2s-3]$ and $[2s-2,J-1]$ contain $b$ and $c$. Recipe rows with multiple layouts ask for a counterexample on which all layouts fail. Each layout has its own collision witnesses. A final integer query independently checks that the table covers all ordered $0\le a\le b\le c\le J$ up to reflection. [Fixed recipe table](recipes.json) · [Exact verifier](verify.py)

Run `python -I -B small.py` for the exhaustive small cases. Run `python -I -B verify.py` with `z3-solver 4.13.3` for the 124 unbounded checks, complete coverage and literal controls. One control at order 35 uses prescribed sites $(0,15,30)$. It places C at the first end with labels $(0,44,45)$ and F at the other end. The verification includes this layout and deliberately unsuccessful choices. [Verification record](../../verification.json)

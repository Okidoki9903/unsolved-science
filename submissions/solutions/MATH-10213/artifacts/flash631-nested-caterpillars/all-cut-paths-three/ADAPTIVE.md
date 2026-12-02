# The adaptive construction at orders \(4s-1\) from 539 triangles

The [two-pivot construction and finite bridge](bridge/PIVOTS.md) improve the cutoff to 151 triangles.

The [direct donor proof](DIRECT.md) can use the actual error counts in the four pieces. The largest sufficient value of \(s\) is then 135. Every opposite-center case above this cutoff is covered either by these donors, the two source layouts, or the [extreme-case check](EXTREME.md). The [equal-center theorem](EQUAL-17.md) covers the other central pattern.

## Parameter records

Write the two normalized halves in the order used in the [four-piece reduction](FOUR-PIECES.md). A half's record is \((j,x,y,f)\). Its first \(s-j\) moves have \(x\) exceptions to L, its remaining moves have \(y\) exceptions to R, and \(f\) indicates an initial L. Write \((h,X,Y,F)\) for the record of the other half, read backwards with letters interchanged. Then \(a=s+k\) where \(k=y-j-x\), and \(\Delta=k-(Y-h-X)\). The number of R's in the original third piece is \(Y\). The necessary conditions imply

\[
1\le j,h\le4,\quad 0\le x,X\le6,\quad 0\le y,Y\le9,\quad |\Delta|\le2,
\quad x+y+X+Y\le14.
\]

In addition \(y\le2j+1\), and \(x\le3+[Y>0]+2F-\Delta-2j\). Indeed the next move after the center can be R only if the opposite normalized inner piece contains an exceptional L. The original last-move R indicator is \(F\). Interchange the two records and negate \(\Delta\) for the other two inequalities. A half with zero early exceptions starts with L. The code `approved` uses exactly these necessary conditions. Enumerating the rectangular integer ranges leaves 1,468 ordered pairs of records, including any that may fail further necessary conditions.

## Adaptive choices

Set \(q_0=\max(2,-\Delta,4-k-f)\), \(q_1=q_0+x+1\). Let \(q\) run from \(q_0\) through \(q_1\). There are \(x+2\) consecutive candidates and only \(x\) R's before the prospective F collision. Use the same early L joint for all choices. Reserve an R run of length at least \(q_1+Y\). For a choice \(q\), the actual number of deleted R's is at most \(r=q+Y-1\); the following calculations consistently use this upper bound. Write

\[
 v=k-1+q+f,\qquad z=k+q+x+2,\qquad L=q+y,
\]

so the central left coordinate is \(u=s+v\), the two terminal deficits are between four and \(z\), and \(q\le u-A\le L\). The upper deficit bound follows from \(V\ge12s-2-x-(1-f)\). Set

\[
 t=\max(1,2z-3+L,r-3q+3Y),\qquad D=L+t+r+1.
\]

Use consecutive regular donor distances starting at \(t\). The upper graft excesses are between \(1+t-L\) and \(t+r-q\). Their minimum exceeds the maximum terminal-switched excess \(2z-3\). Lower graft deficits are at least \(q+2+t>z\) and at most \(D\). Their switched high excesses are at least \(2(q+2+t)-3-3Y>t+r-q\) by the second choice of \(t\), and at most \(2D-3\). Thus all donor marks and switched tips separate by the same comparisons as in the direct proof.

The following lower bounds on \(s\) are used by `settings`. Each is checked for every possible \(q\) in the interval.

| Required lower bound | What it ensures |
|---|---|
| \(12\) | Earlier half-count reduction applies |
| \((q_1+Y-1)(y+1)+y-j+2\) | At least one R run in the second piece survives all possible deletions |
| \(j+2x+2\) | First piece has an L run of length at least two |
| \(2j+x+k+q_1+2\) | A possible F collision occurs before the R deletion, so its prefix is independent of \(q\) |
| \(v+2D-1\) | Every switched high is below the opening private \(8s-1\) |
| \(D+1,\ r+D-h+3\) | The late rows through index \(D\) precede the dropped gap term and use only the third piece |
| \(\lceil(D+t+r+3)/2\rceil,\ t+r+2\) | Those rows precede the donor interval and all donor rows use the tail formula |
| \(r+2\) | The extra \(q\) left moves lie after every selected early-high index |
| \(k+q-\Delta+3\) | \(F_*\) is below the final right endpoint and selected early lows are below the final left endpoint |
| \(\lfloor(D+\Delta+r-k-q-2)/3\rfloor+1\) | Every graft mark is above the final left endpoint |

The early highs remain strictly below the last right endpoint since \(q\ge-\Delta\). The terminal-switched excess is positive because a deficit of at least four needs a late index \(j\ge2\), and its excess is \(j+Y_j-1\). The bounds ensure that the third piece contains a \((q+1)\)st L: its length is \(s+h-1\) and it contains at most \(Y\) R's. The stronger late-row bound \(s\ge r+D-h+3\) suffices. In each cell we may use either reading. Taking the smaller of the two sufficient thresholds and maximizing over all 1,468 cells gives **135**. The largest cell permits \((j,x,y,f)=(h,X,Y,F)=(1,4,1,1)\).

Run python -I -B -O adaptive.py --bounds-only for the integer enumeration or omit --bounds-only to replay a literal labeling at the individual cutoff in each of the 1,468 cells. The latter checks complete graphs, including 2,825 terminal switches and 4,206 regular donor switches. The counts are controls; the inequalities prove coverage for arbitrary error locations and every higher order.

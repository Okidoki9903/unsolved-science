# How many alternating-joint shapes can be missed at order \(4m\)?

Let \(\phi=(1+\sqrt5)/2\). Among the unlabelled \(4m\)-triangle cacti obtained by placing arbitrarily many triangles on any joints of one parity of a snake, the fraction for which the constructions here fail is
\[
 O\bigl(m^8\phi^{-2\lfloor4m/3\rfloor}\bigr).
\]
There is a deterministic reason for this estimate. Write the moves so that only L can repeat. The [earlier proof](ALTERNATING-ZERO.md) handles a bare end or a central L. In the remaining word, the center is R with L neighbors and both endpoints have LL. Starting just beyond either neighbor of the center, read \(J=\lfloor4m/3\rfloor-1\) moves towards that end. Five occurrences of consecutive LL in either of these two windows suffice for a graceful labeling, independently of every other move. Overlapping occurrences count separately. The [shared-end construction](ALTERNATING-REPEAT.md) also covers every case with at most \(2m+1\) cut vertices.

## A Skolem pairing with the unit at the beginning

We use the ordinary order-\(4m\) pairing obtained by reversing the order-\(4m-1\) Langford construction and adjoining a unit pair. The table below also verifies the pairing directly. An interval of width \(W\), with its private label \(g\) units from one endpoint, gives edge lengths \(g,W-g,W\). Its Skolem slots are \(q=W-4m,\ p=q-g\). [Davies, 1959](https://doi.org/10.1017/S0025557200041693)

| Row in decreasing width | \(W\) | \(g\) |
|---|---:|---:|
| A | \(12m\) | \(1\) |
| Early, \(1\le i<m\) | \(12m-1-i\) | \(4m-1-2i\) |
| H at \(i=m\) | \(11m-1\) | \(4m-1\) |
| Early, \(m<i<2m\) | \(12m-1-i\) | \(4m-2i\) |
| B at \(i=2m\) | \(10m-1\) | \(4m\) |
| F | \(8m\) | \(2m\) |
| Late \(1\le j\le2m-2,\ I=[j\ge m]\) | \(8m-j-I\) | \(4m-2j-I\) |

The gaps fill \(1,\ldots,4m\) once. The late bottom slots \(p=j\) fill \(1,\ldots,2m-2\). B and F supply \(2m-1,2m\). The late top slots fill \(2m+1,\ldots,4m-1\) except \(3m\), which belongs to H. F supplies \(4m\). The bottom slots of the two early streams fill \(4m+1,\ldots,6m-2\). B supplies \(6m-1\). The early top slots, H and A fill \(6m,\ldots,8m\). This proves the required partition for all \(m\ge3\).

## Locating a possible failure

Start the intervals at \([0,12m]\) and follow the prescribed moves. The first L skips 1, which is A's private label. Write \(u=L_B\) and number word positions from zero. The move into B is the central R at \(2m-1\), and the following L takes the left endpoint to \(u+2m-1\). On early regular rows take \(L_i+g_i\) when it is at most \(u+2m-2\), otherwise take \(R_i-g_i\). Put the high private \(7m+L_H\) on H and \(u+6m-1\) on B. Initially choose \(u+8m-1\) on F and all left privates on the late rows.

The regular low candidates strictly decrease, including across H, and end at \(u+2\). Their high candidates strictly increase. H's high is above B's because \(u-L_H\le m\), and is at most \(8m+1\). Each selected early high exceeds \(8m+1\): before H the high is \(8m+i+L_i\) with \(L_1=2\), and the later highs increase. Late privates strictly decrease from at most \(u+6m-2\) to three above the last left endpoint. This includes the late width-two step, where the gap drops by three. All these privates are strictly below B's high. The first F choice is above B and H for \(m\ge6\), since \(u\ge m\).

Let \(a\) be the number of right letters before the center and \(x_i\) the number before index \(i\). The first move gives an extra left unit, so \(u=2m-a\). No early high is needed after H: for \(i\ge m+1\), its low candidate is \(4m+1-i-x_i\le4m-a-2\) since \(a\le m-2\). For a high before H put \(d=u-L_i\). High selection requires \(2i+d\le2m\), and \(d\ge\lfloor(2m-i)/2\rfloor\) by absence of RR. Thus \(3i\le2m+1\). The inequality \(i-d\ge2\) would imply \(3i\ge2m+3\), which is impossible. All early high privates are therefore at most \(u+8m+1\). The least right endpoint is at least \(u+9m\), because after the center there are at most \(m-2\) right letters and at most one extra right unit. The only possible coincidence with F's first choice is an early high private.

In that event choose F's other private, \(u+4m-1\). It is above the largest left endpoint, which is at most \(u+4m-2\). It can meet only one late low private. Let that row be \(j\), with \(b_j\) right letters since F and \(\delta_j\) the extra right unit if the late width-two step has occurred and went right. Equality of these low privates gives
\[
j+b_j+\delta_j=2m .
\]
Thus \(j\ge m\) as \(b_j\le\lceil j/2\rceil\) and \(\delta_j=0\) for \(j<m\). Put \(t=b_j+\delta_j\), so \(j+t=2m\). The late right alternative is \(u+10m-3t\). Its gap below its own right endpoint is \(2t-1\); at most \(t-2\) unit moves remain, so it is below every right endpoint. Since \(2b_j\le j+1\), one has \(3t\le2m+3\). Thus this alternative is above H, B, the late low stream and F's low choice for \(m\ge6\). Failure requires equality with an early high, hence \(3t\ge2m-1\).

In particular \(j=2m-t\ge J\). Among the first \(j\) letters since F the number of LL pairs is at most \(j+1-2b_j\): all pairs involving an R cross between different letters, apart from the missing neighbor at each outer end. Therefore the number of LL pairs is at most \(2m+1-3t+2\delta_j\le4\). The first \(J\) letters satisfy the same bound. Reversing the word yields the other window, proving the stated condition.

## Counting the exceptions

A length-\(J\) word without RR and with at most four LL pairs is determined by its first letter and at most four positions of repeated letters. Each such window has at most \(2\sum_{k=0}^4\binom{J-1}{k}=O(m^4)\) possibilities. For failure both windows must satisfy this restriction. The total number of words without RR on any interval of length \(l\) is the Fibonacci number \(F_{l+2}\), bounded above and below by positive constants times \(\phi^l\). Dropping boundary conditions on the two exterior intervals gives at most \(O(m^8\phi^{4m-1-2J})\) exceptional words. The total is of order \(\phi^{4m-1}\). Every graph shape has between one and four representatives, so the same upper bound on the exceptional fraction holds for the uniform count of graph shapes.

The [literal checker](alternating_davies.py) verifies every incidence, vertex label, edge difference and Skolem slot on each successful layout. Among 3,539 oriented repeated-end words at \(m=3,4,5,6\) it found 18 unsuccessful orientations; among 504 further larger trials it found 32. Each unsuccessful orientation satisfied the four-pair window bound. At \(m=1,2\) the window is too short to contain five LL pairs. The argument for \(m\ge6\) and the finite check cover every remaining order.

# Pure triangular snakes of order 4m+2 from hooked Skolem pairs

For every m ≥ 0, a hooked Skolem pairing gives an almost-graceful labeling of the pure triangular snake with n=4m+2 triangles. The existence of the labeling is Moulton’s theorem. This result specifies how to place the Schur triples belonging to a hooked pairing so that consecutive triangles alone meet. [Moulton's publication](https://combinatorialpress.com/ars/vol28/)

The construction uses Hilton's hooked pairing for m ≥ 3. Write each pair as (q−g,q) and number rows i starting at zero. The following rows are in decreasing order of q. [Alkasasbeh, Table 3.14, reproducing Hilton's construction](https://files01.core.ac.uk/download/491343147.pdf#page=111) · [Alkasasbeh, Dyer and Howell, Table 14, p. 128](https://combinatorialpress.com/article/ars/graceful-labellings-of-variable-windmills-using-skolem-type-sequences.pdf#page=20)

| Class | Index | q | g |
|---|---|---:|---:|
| A | i=0 | 8m+5 | 2m+3 |
| B | 1≤i≤m−2 | 8m+4−i | 4m+1−2i |
| C | i=m−1 | 7m+5 | 1 |
| D | m≤i≤2m−1 | 8m+3−i | 4m+1−2i |
| F | i=2m | 6m+3 | 4m+1 |
| G | i=2m+1+j, 0≤j≤2m | 4m+3−j | 4m+2−2j |

Use an interval [L,R] of width n+q on each row. Start at [0,3n+1]. Move R on odd rows and L on positive even rows, keeping the other endpoint fixed. Thus each new endpoint stays distinct, only consecutive intervals share endpoints and the first move skips 3n. Choose a private vertex L+g on A and F, and R−g throughout G. On C use L+1 when m is even and R−1 when m is odd. On B and D use L+g whenever it is at least 2m+4, otherwise use R−g. One triangle then contributes g,n+q−g,n+q, giving the prescribed complete high-hole spectrum.

Here is the separation argument for m ≥ 7. Write e=1 if m is even and e=0 otherwise. Through F the left endpoint is floor(i/2), increased by e on D and F: the only extra movement is the width drop by two entering D. On the last run it starts at m+e and ends at 2m+e. The right endpoints of G fill [8m+5+e,9m+5+e], while all earlier right endpoints are at least 11m+5+e.

* The A private is 2m+3, just above every left endpoint. The left choices on B,D lie from 2m+4 through 4m−1. Their candidates strictly decrease along both runs. Between the last B and the first D, g falls by four while L grows by at most two.
* F uses 5m+e+1. The G private labels strictly increase from 5m+e+3 to 8m+e+3, ending two below the lowest right endpoint.
* Right choices on B,D are strictly increasing, since each gap falls by two while the right endpoint falls by at most one at unit steps. Across C the decrease in width is three and the decrease in g is four. If L+g < 2m+4, then 3i/2 > 2m−7/2, since L ≥ i/2−1/2. Substitution in R−g = L+8m+i+5 on B, or L+8m+i+4 on D, gives R−g > 10m. This exceeds the largest G right endpoint. On the final D row the right candidate equals 11m+e+2, three below the lowest early right endpoint.
* The two-unit move after C skips the C private on the chosen side. In the left case this private is below 2m, so none of the other private choices reaches it. In the right case it is above the minimum early right endpoint and therefore above all other privates.

The displayed families have disjoint labels. The alternating endpoint moves ensure that the shared vertex changes at each interior row. The labels consequently form a pure snake and omit 3n. For 0≤m≤6 the common checker gives direct finite certificates. It uses the displayed formulas at m=4,5,6 and the private-placement word LLRLLRRLLLLRLR in row order at m=3. The literal examples at m=0,1,2 recover hooked Skolem pairs from their own edge differences. At m=0 the triangles (0,2,7) and (0,1,4) give the pairs (3,5) and (1,2). [Exact checker](check.py)

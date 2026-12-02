# Degree-six cacti at orders 4m+2

For every integer m ≥ 1, let n = 4m+2. There are at least

    2^floor((2m−1)/4)

pairwise nonisomorphic triangular cacti of order n and maximum degree at most six. They have vertex labels in [0,3n+1] omitting 3n, and edge differences 1 through 3n−1 and 3n+1.

## The intervals

The following is O'Keefe's hooked Skolem pairing in decreasing order of the right endpoint q. The pair is (q−g,q), and g is its gap. These pairs partition [1,2n−1] together with 2n+1; their gaps partition [1,n]. Both facts can also be read directly from the displayed ranges. [O'Keefe, Verification of a Conjecture of Th. Skolem](https://doi.org/10.7146/math.scand.a-10624) · [Blackburn and Etzion, Figure 1 reproducing O'Keefe's pairs](https://pure.royalholloway.ac.uk/files/41150489/sts_sequencing_final.pdf#page=21)

| Row | q | g | Indices |
|---|---:|---:|---|
| First | 8m+5 | 4m+2 | one |
| B | 8m+4−i | 4m+1−2i | 1 ≤ i ≤ m−1 |
| C | 7m+4 | 1 | one |
| D | 7m+3−i | 2m+1−2i | 1 ≤ i ≤ m−1 |
| E | 6m+3 | 2m+1 | one |
| F | 6m+2 | 4m+1 | one |
| Last run | 4m+2−i | 4m+2−2i | 1 ≤ i ≤ 2m |

The row (q,g) gets a closed interval [L,R] of width n+q. The first interval begins at zero. At each subsequent row shrink the previous interval to the new width by moving just one endpoint. Write L or R for the moved endpoint. Add a triangle with endpoints L,R and private vertex either L+g or R−g. Its differences are g, n+q−g and n+q, giving exactly the claimed spectrum.

Through F put j = 8m+5−q. If the width drops by two, move the right endpoint. If it drops by one, move the left endpoint unless 3 divides the new j, in which case move the right. For m ≡ 1 modulo 3, change the unit move into F to right. For m ≡ 2 modulo 3, set the unit moves into j=m and j=m+1 to right and left, respectively. The first two-unit drop skips the forbidden vertex label 3n for m ≥ 3. Move the left endpoint on the drop of 2m+1 that starts the last run. The 2m−1 unit drops still to come are grouped into fours. Each complete group independently uses RLRL or RRLL. Use the prefix of RLR of the required length on the last incomplete group.

On the first row and rows B and D use L+g if L+g ≤ 16m/5, and R−g otherwise. On C,E,F use R−g. On the last run use L+g throughout. For m=5 the cutoff is 15 instead of 16. For m=2 use the left private on E and apply the displayed j=m,m+1 choices even at the initial drop. For m=1 use the literal six triangles (0,13,19), (2,3,19), (2,14,17), (2,7,16), (5,9,16), (6,8,16).

## Checking the vertices

In this paragraph assume m ≥ 100. The early left endpoint at j satisfies 2j/3−4 ≤ L ≤ 2j/3+1. Indeed, start with a left move at every integer step except multiples of three. The first right move suppresses two such steps. For m ≡ 0,1,2 modulo 3 the other two-unit right move suppresses respectively one, one or two. When the F move is changed it suppresses only one additional step. The exchange at j=m,m+1 temporarily suppresses one step before the second double drop, then restores it. Write l for the left endpoint at F. Then

    4m/3−2 ≤ l ≤ 4m/3+3.

The early left endpoints lie in [0,l]. The late left endpoints range from l+2m+1 to l+3m, because the last 2m−1 unit steps include m−1 left moves and m right moves. All right endpoints are at least l+9m+4. Within each endpoint sequence a repeated label is the endpoint shared by successive intervals.

1. On the first, B and D rows the candidates L+g strictly decrease and R−g strictly increase. Within either run g falls by two, while L or R moves by one. At the first join g falls by three and the width by two. Passing over C, g falls by four and the width by three. The lowest L+g, on the final D row, is at least l+1 because g=3 and only two unit steps precede F. Thus the left choices lie in (l,16m/5], below the first late left endpoint.
2. On these same rows g=4m+c−2j with c in {2,3,5}. If L+g > 16m/5, the upper bound on L gives j < 3m/5+5. Substitution into R−g = 8m+7−c+j+L puts all right choices in [8m+2,9m+15]. The first and last inequalities allow for rounding.
3. The private labels on the last run decrease strictly. Their extreme values are l+6m+1 and l+3m+2. They avoid all left endpoints and earlier left choices. The F private label equals l+6m+3, greater than every last-run private and less than 8m+2. The E private lies in [l+8m+3,l+8m+4], above 9m+15 and below every right endpoint. These interval comparisons hold for m ≥ 100.
4. The C private is R at C minus one. The following two-unit right move skips it. It is below all earlier right endpoints and above all later ones. It exceeds 11m, whereas every other private is below 10m.

These inequalities exclude every collision except the intended shared endpoints. Each row after the first adds one endpoint and one private vertex to the graph and meets the earlier graph just at its retained endpoint. The graph is therefore a triangular cactus. The construction never leaves the first interval, and all private labels lie below the forbidden value 3n.

## Recovering the choices from a graph

A maximal run of u moves of one endpoint gives one cut vertex, incident to u+1 triangles. Positive-width decreases make that endpoint permanently fresh when it moves again. Consecutive cut vertices are joined by their transition triangle, so the graph induced on its cut vertices is a path. Reading the numbers of incident triangles, minus one, recovers the run lengths up to reversal.

The ordinary early unit moves follow the repeated word LLR. The first drop and the next move give RR. Near the second double drop, the moves into j=m,m+1,m+3,m+4 are respectively RLRL for m ≡ 0 (mod 3), LLRL for m ≡ 1, and RLRR for m ≡ 2. In the last case the immediately preceding and following moves are both left. For m ≡ 0,1,2, the consecutive moves into E,F and then the first late row are respectively LRL, LRL and RLL: in the first two cases E is left and F is right. In the third case the immediately earlier unit move is left. The first free group starts right. These checks show that all runs have length at most two for m ≥ 100. Complete tail groups start right and end left, and their internal runs have length at most two. Every cut vertex is incident to at most three triangles, giving maximum graph degree six.

The first run has length two and the final run length one for m ≥ 3. Indeed, the remainder of 2m−1 modulo four is one or three, giving the terminal R or RLR after a complete group that ends in L. Thus the intrinsic sequence distinguishes its starting end. The initial letter is known, so all choices are recovered. The two smaller cases each have just one program.

## Finite verification through m=99

For each m=1,…,99 the verifier checks the all-zero and all-one tail words. These two checks suffice for label injectivity for **every** assignment of the group bits. All earlier groups have the same net movement whichever option is taken. Hence at each late row its two possible private labels are exactly those in the two checked words. The endpoint sets visited in the last run are independent of the bits: the two endpoints move monotonically by unit steps, and their final positions are fixed. The late private labels decrease strictly for every word, so they cannot coincide with one another. Consequently an unwanted collision would occur in one of the two checked words. The degree and initial/terminal run claims transfer as well, because adjacent complete groups always meet across an LR boundary and the first tail letter is always right. The fixed six triangles for m=1 are checked directly.

Run `python -I -B near2.py`. The checker reconstructs the pairing, triangle spectrum, forbidden label, vertex count, degree bound and degree sequence along the induced path of cut vertices. It verifies all 198 extreme programs at m=1,…,99 and runs 380 further controls at 76 values of m from 100 to 1000. Another 256 programs at m=100 yield 256 distinct path signatures. [Exact checker](near2.py)

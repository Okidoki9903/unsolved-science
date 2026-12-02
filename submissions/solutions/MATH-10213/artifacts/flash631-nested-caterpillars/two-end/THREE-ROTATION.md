# All two-end fan loads at final order $4s-1$

The two end runs have lengths $2\le a\le b$ and $a+b\le4s-2$, as in the [two-end theorem](README.md). A finite replay covers $s\le15$. The following constructions cover $s\ge16$, with the full hooked vertex and edge spectrum.

## Large end loads

For $b\ge2s$ and equal parities of $a,b$, the [shorter shifted-table tests](hooked_three_fast.py) already establish coverage. [Placement details](OTHER-RANGES.md#final-order-4s-1)

If the parities differ, the first and final runs consist of the same letter. Read the larger run first, with L as the repeated letter, and use shifted Bang. The large move at index $2s-1$ is inside that run. The last early left endpoint is $v=2s+2$. The regular early low tips are all at most $4s-3=v+2s-5$ and exceed $v$; they fit before the first late left endpoint. Use the opening and unit holes as usual. B1, H and F take high tips $8s+2,8s+1,8s+3$, respectively. K and J have the distinct low tips $v+6s-5$ and one of $v+6s-6,v+6s-4$. The regular late lows decrease strictly from at most $v+6s-7$ to above the final left endpoint. The last move is L. There are at most $s-2$ right moves in the entire alternating part and at most one additional right unit after the macro. The terminal high is therefore at least $9s+2$, strictly above the other tips and still below the right rail. These placements give the large-end case. [Shifted Bang table and opening construction](../density/DENSITY-ONE-THREE.md)

## One more direct O'Keefe rule

For $b\le2s-1$, retain the two shifted layouts and their sufficient tests as alternatives. Also allow the original O'Keefe table, with both choices of private side on H and F, as follows. Normalize its macro move at index $2s-1$ to L. Let $u$ be the earlier left endpoint, let $L_*,R_*$ be the preterminal endpoints, and write $Z_L,Z_R$ for the terminal interval. The terminal row has width $5s$, gap one and width decrease $s+1$. Its tip is $Z_R-1$ when the final move is L and $Z_L+1$ when it is R. Put $8s-1$ at A. On the regular early rows use the lows below $u+2s$ and the highs otherwise. The two choices at H are $u+6s$ and $u+4s-2$; at F they are $u+8s-1$ and $u+4s-1$. [Original table](../density/O-THREE-DENSITY.md)

Normally choose all regular late lows. If such a low equals the new terminal left endpoint, H's chosen low, or F's chosen low, switch that one late row to its high. Each target affects at most one row. This rule retains a simple geometry even when H has to use its low. At late index $j$, write $p_j$ for the number of left moves from F up to that row, $d$ for the remaining left moves before the terminal row, and $I=[j\ge s]$. Its width and gap are
$$
W_j=8s-2-j,\qquad g_j=4s-1-2j-2I.
$$
Its left endpoint is $u+2s+p_j$. If its low equals the new terminal left endpoint, then $g_j=d+s+1$. Its high lies below $R_*$ by
$$
j-s+4+2d=s/2+3-I+3d/2>1.
$$
It is at least $u+7s$, because its expression is $u+9s-3+p_j-j-d$ and $j+d\le2s-3$. If its low equals H's low or F's low, then $g_j=2s-2-p_j$ or $2s-1-p_j$. Its high lies below $R_*$ by $j+1+d-p_j\ge1$ or $j+2+d-p_j\ge2$. In either case $j\ge s-1$, so its high exceeds $u+6s$. Thus all switched highs clear the ordinary late lows and the old right rail. They are distinct from one another because the late high sequence increases strictly.

The ordinary early lows are strictly decreasing, exceed $u$, and stay below the first late left endpoint. Their high candidates increase strictly, start above A's tip, and exceed all unaltered late lows, which are at most $u+6s-2\le8s-2$. H's low exceeds $L_*$, since $L_*\le u+4s-3$. F's low exceeds it by another unit. The hook is the skipped mark from the first width-two step. Reflect all marks after an opening L to leave $12s-3$ unused. All remaining possible coincidences involve fixed tips, terminal vertices, switched highs, or a selected early high. The bad formula tests these coincidences and rejects an early high reaching the preterminal right rail. [Integer conditions](direct_three.py)

## Coverage and replay

For each parity couple, the final query asks whether all choices of H and F in the direct rule, both orientations, and both unit forms of the two shifted rules fail. The four quantifier-free integer queries for $s\ge16,\ b\le2s-1$ are UNSAT.

    python -I -B direct_three.py --min 16
    python -I -B direct_three.py --equal --min 16

For $s\le15$, [small_check.py](small_check.py) covers $s\le8$ in this order class and [generic_literal.py](generic_literal.py) checks every pair for $8\le s\le15$. Its additional larger controls are independent of the proof. The finite scorer checks all differences, each hooked position, and the exact prescribed cut-path word up to reversal. [Mixed-parity integer replay](verified.json) · [Equal-parity integer replay](verified.json) · [Literal final rules](third_literal.py)

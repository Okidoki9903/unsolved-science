# All two-end fan loads at final order $4m$

Use the word and sorted end-run lengths $2\le a\le b$ from the [two-end theorem](README.md). For $m\ge6$, the following rules cover every shape. The finite replay covers all earlier orders.

If $b\ge2m$, put that end first in the reversed Skolem pairing. The large move is then L inside the initial fan, and the ordinary early lows all land in the gap on the left. The exact placements are given in the [large-fan argument](OTHER-RANGES.md#final-order-4m-with-a-large-end).

## Reversed Skolem pairing with a small leading fan

Normalize the large move at index $2m-1$ to L. The unit row is at $m-1$ and can take either placement. Let $u$ be the left endpoint at the last early row and let $\theta$ be the previous move's L indicator. The first late left endpoint is $u+2m-1$. Choose the regular early lows up to $u+2m-2-\theta$ and the highs otherwise. Put $u+6m+1$ at the last early row. On the preceding exceptional row take $u+2m-2$ when $\theta=1$, or $u+8m+2$ when $\theta=0$. If it is the high choice, require it below the last right endpoint and distinct from every chosen regular high. All late tips take their low candidate. They strictly decrease from $u+6m-1$ to two above the final left endpoint. Each regular early low exceeds $u$; the high stream increases strictly and starts above all the low and late streams. Thus it only remains to check that the chosen highs avoid the exceptional high and the final right rail. [Reverse-table bad conditions](ordinary_symbolic.py)

## Original Skolem pairing with late switches

Use the original decreasing-width table with the last gap-one row retained. Normalize its macro move at index $2m$ to L. Write $u$ for the preceding left endpoint. Each regular early row takes its low candidate up to $u+2m$, in the gap above $u$ and below the first late left endpoint $u+2m+1$. Otherwise take its high. Put the high $u+6m+1$ on H. Try either F high $u+8m+1$ or F low $u+4m$. Use the terminal tip one unit inside the endpoint retained on the final step. That final width decrease is $m+1$. All regular late rows initially use their low candidate. Switch a late row to high if its low equals the new terminal left endpoint or the chosen F low. The late low candidates decrease strictly. Each of the two possible target labels affects at most one row.

For late index $j$, let $p_j$ count the left moves from F to that row and let $d$ count the remaining left moves before the terminal row. Write $I=[j\ge m]$, so the gap is $4m-1-2j-2I$. The high candidate is $u+6m+1+p_j+j+2I$. If the low equals the terminal left endpoint, its gap is $d+m+1$. The high lies below the preterminal right rail by
$$
j-m+4+2d=m/2+3-I+3d/2>1.
$$
It is above $u+7m+1$, using the expression $u+9m-1+p_j-j-d$ with $j+d\le2m-3$. If the low equals F low, the gap is $2m-1-p_j$, so the right clearance is $j+2+d-p_j\ge2$. Equality with F low also forces $j\ge m-1$, giving a high at least $u+7m$. Both changed highs are above H and every unchanged late low. The high candidates are strictly increasing on the late rows, so the two changed highs differ when both are used.

The tests therefore only need to exclude a fixed mark that equals a terminal endpoint, a changed high that equals the terminal right endpoint or F high, and any selected early high outside the preterminal right gap or coinciding with a fixed or changed high. The [short query](zero_fast.py) uses exactly these exclusions. [Literal construction](zero_literal.py)

## Complete coverage

For opposite parities of $a,b$ and $b\le2m-1$, ask whether both reversed unit forms and both original choices of F fail in both directions. The two queries are UNSAT. The even/even class also passes this check.

In the odd/odd class the end letters agree and the center is R whenever $a+b<2m$. If $a+b\ge2m$, the [existing terminal repeat theorem](../alternating/ALTERNATING-REPEAT.md) applies because there are at most $2m+1$ cuts. If $b\ge2m-\lfloor4m/3\rfloor+5$, the [Davies window](../alternating/ALTERNATING-DAVIES.md) contains at least six consecutive L letters at that end. Its rule therefore labels the shape. In the remaining range we also test both existing terminal repeat and Davies local switches. For the latter, failure requires the initial F high to be used by an early row, and then the late row meeting F low to have its alternate high used by an early row as well. The final odd/odd query is UNSAT.

The independent literal program rebuilt 5,560 $4m$ controls. It used reversed Skolem on 4,348, original Skolem with its checked switches on 1,194, the terminal repeat rule on 17 and Davies on one. [Literal replay](verified.json) · [Residual integer replay](verified.json)

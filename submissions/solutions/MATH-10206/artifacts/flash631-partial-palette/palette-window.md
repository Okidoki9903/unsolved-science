# A quadratic construction for consecutive palette reversals

For every integer $s\geq1$, a graph on $s^2+7s+9$ vertices has two reachable partial positions. Alice moves next in one, and Bob moves next in the other. From either position Alice wins with three colors, while Bob wins with every palette size from four through $3+s$. Vertex choice is unrestricted in all these games.

## Graph and prefixes

Start with anchors $a,b,d$ forming a triangle. Index $s+1$ disjoint copies of $K_{4,2}$ by $0,\ldots,s$. In each copy $i$, distinguish a vertex $B_i$ on its side of size four. Call the other five vertices ordinary. Join every vertex of every copy to $d$.

For each index $i$, add $s$ vertices of type $i$. Each is adjacent to $a,b$ and to all five ordinary vertices of every copy other than $i$. These trigger vertices have no edges among themselves. Their total number $s(s+1)$ is even. The order of the graph is $3+6(s+1)+s(s+1)$, which is odd.

For the Alice-next position, color $a,d$ with their namesake colors in that order. For the Bob-next position, color $a,b,d$ in that order. Both histories are legal in every palette considered.

## Alice's three-color strategy

If needed, Alice first plays $b=b$. Every trigger can now use only $d$, and every bipartite vertex can use $a,b$. Trigger moves in $d$ do not change the bipartite lists. Alice pairs the triggers and answers a move on a trigger with its partner.

If Bob first enters a bipartite copy, Alice plays the other color on the opposite side. Each of the four remaining vertices in that copy then has one forced color, and she divides them into two pairs. A later Bob move in a pair receives Alice's reply in that pair. The replies remain legal across copies because the only shared neighbors are anchors and triggers carrying $d$.

## Bob's strategy with $3+t$ colors for $1\leq t\leq s$

Bob uses his first $t$ turns to color triggers in distinct attack colors, avoiding the color of $b$ if it has already been assigned and always avoiding $a,d$. Stop if a vertex has no legal color at any point.

After an Alice move in copy $i$, Bob uses type $i$. After an Alice move on a type-$j$ trigger, he uses a type different from $j$. If Alice played $b$, or before the first Bob move in the Bob-next position, he can use any type. In one round of up to two moves, at most one trigger of any given type is colored. Before Bob's $r$-th turn a trigger of the required type is therefore still free, since $r\leq s$.

After each Bob move, every color used so far is either on an anchor or is an attack color. If Alice just introduced a new color away from the anchors, Bob uses that same color. His trigger is nonadjacent to Alice's vertex because he chose the type of her copy or because all triggers are independent. If Alice used an existing color or colored $b$, Bob uses a globally unused color. At most three colors have been used on anchors and fewer than $t$ are attack colors, so such a choice exists. This proves the invariant by induction.

Bob used at most $t$ types. Choose a copy $h$ whose type he never used. This copy is untouched, because a prior Alice move there would have made Bob use type $h$. All five ordinary vertices in it see the $t$ attack colors and $d$. The vertex $B_h$ sees only $d$ outside its own copy, so it can use any attack color. The ordinary vertices have the same list, with at most two colors. If they have fewer than two, the edge between two ordinary vertices cannot be properly completed. More generally, every subsequent exterior move either preserves both surviving names or removes a name from all five ordinary vertices at once. That removal already prevents completion as long as those five vertices are untouched.

After Bob's $t$-th move, $2+2t$ vertices have been colored in either starting convention. There are a positive odd number of uncolored vertices outside copy $h$. An Alice move inside the copy in either shared color allows Bob to play the other shared color on a different vertex on the same side. This blocks an opposite ordinary vertex. If Alice uses an attack color at $B_h$, Bob plays outside. If she plays outside, Bob colors $B_h$ with an attack color. There are now an even number of outside vertices. Bob answers every further outside move by playing outside, unless a block or a loss of a shared color has already made completion impossible. When Alice has to enter the remaining $K_{3,2}$, the same-side reply blocks an opposite ordinary vertex.

## Finite checks

Run `python -B verify_polynomial.py --json`. The standalone checker constructs the graph independently at $s=1,2,3$, checks both prefixes, and verifies every requested higher-palette strategy. Its upper cases group Alice's actions by role, type and named color, with an overapproximation of legal actions where omitted exterior assignments could forbid a move. It checks all represented strategy transitions and literal local replies. These counts describe strategy verification. A separate optimized minimax run on the common 17-vertex graph agreed at both palettes for both prefixes. Hostile controls exercised trigger supply, new names, and a uniform list loss that immediately blocks the blank anchor $b$.

The general proof is also available in [Interval.lean](Interval.lean). Its vertex enumeration, legal histories, and ordinary alternating-game theorem are named `vertexCount`, `histories`, and `ordinaryInterval` in the `PaletteGap` namespace. The theorem quantifies over all interval widths.

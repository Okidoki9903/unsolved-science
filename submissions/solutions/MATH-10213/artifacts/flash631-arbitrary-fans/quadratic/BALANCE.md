# Balancing fan weights while keeping the largest fan at zero

Give each vertex of a triangular cactus a nonnegative weight (the number of bare petals to add there). Let $W>0$ be the sum and $p$ the largest individual weight. Fix **any** vertex of weight $p$ as the zero root. There is a proper three-coloring, with root color A, for which a single other color, C, has weight at least

$$ (W-p)/4. $$

The remaining two colors together have weight at least $(W-p)/2$. If $k\ge2$ vertices carry the prescribed fan counts, one C vertex has weight at least $(W-p)/(4(k-1))$, and the zero root itself has weight $p\ge W/k$. A common factor of $1/4$ in the high-side bound is best possible when the root is fixed.

**Proof.** Among proper three-colorings choose one minimizing the largest class weight $H$. Such colorings exist by adding each block at its parent vertex. We show

$$ H\le (W+p)/2. $$

Only $H>W/2$ needs proof. Call its color red, and the blue and green class weights $B$ and $G$. On the components of the subgraph on red and blue, the differences $d=\text{red weight}-\text{blue weight}$ sum to $H-B>0$. Swapping red and blue on one such component gives another proper coloring. A component with $0<d<H-B$ would reduce both of these class weights below $H$, leaving green below $H$ as well. Thus a component with positive difference carries red weight at least $H-B$. The same argument gives a red–green component carrying red weight at least $H-G$.

These two components have at most one vertex in common. Keeping all red–blue and red–green edges gives a tree: each triangle becomes a two-edge path connecting its three vertices, and the original blocks were joined in a tree pattern. Two common vertices would have one red–blue path and another red–green path between them in that tree. Consequently the common red weight is at most $p$. By inclusion and exclusion it is at least $(H-B)+(H-G)-H=2H-W$. This proves the bound on $H$.

Rename the root's color A, and rename the heavier of the other two colors C. Its weight is at least $(W-H)/2\ge(W-p)/4$. Its complement has weight at least $W-H\ge(W-p)/2$. Without a prescribed zero root one may take the largest class as C; then both sides have weight at least $\min(W/3,(W-p)/2)$.

**Sharp example for the fixed root.** In a triangle $r,u,v$ give $r$ weight $p$ and give $u,v$ weight zero. Attach the same number of petals at $u$ and $v$. Give their new vertices equal weights, with total $W-p$ over all of them, subdividing this weight among enough petals that no vertex exceeds $p$. Each petal at $u$ places half of its weight in the root color and half in the color of $v$, and conversely at $v$. Every coloring with root $r$ therefore places exactly $(W-p)/4$ in each nonroot color. Integer examples follow by scaling rational weights, including examples with a unique largest vertex.

**When the one-hub bound does not apply.** Write $n=e+W$, with $e\ge1$ the number of triangles of the fixed base. At most $e+W-p$ triangles of the final graph are away from the chosen root. If $n\ge378(e+W-p)+94$, the one-hub result applies. Otherwise

$$ W-p>(n-378e-94)/378. $$

In particular, for $n\ge2(378e+94)$, the C side exceeds $n/3024$ and the two low colors exceed $n/1512$. A C hub then exceeds $n/(3024(k-1))$. The C bound also exceeds $n/1513$ whenever $n\ge1513(378e+94)$. [One-hub threshold](../README.md#proof-of-the-quadratic-bound)

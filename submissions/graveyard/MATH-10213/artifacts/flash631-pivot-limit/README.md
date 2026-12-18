# Limits of the conventional Skolem pivot for triangular cacti

The pivot operation displayed by Dyer, Payne, Shalaby and Wicks in 2012 can label only an exponentially decreasing fraction of the unlabelled triangular cacti of order $n$. For every $d\ge5$ there is an explicit $4d$-block cactus with $d$ triangles away from a hub that no collection of these pivots can label. The same obstruction analysis gives a complete classification of the triangular snakes attainable by this operation. Separately, a multiset formula counts the arrangements of $m$ off-hub triangles when the number of vanes is sufficiently large. The order of a cactus means its number of triangular blocks. [Dyer et al. 2012, §5](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=19)

## Scope of the pivot

Start with pairs $(a_i,b_i)$, $1\le i\le n$, with $b_i-a_i=i$. Their positions partition $\{1,\ldots,2n\}$ for an ordinary Skolem pairing. For a hooked pairing the position $2n$ is replaced by $2n+1$. Use the triangle $(0,n+a_i,n+b_i)$, or select index $i$ and replace that triangle by

$$
(i,n+a_i+i,n+b_i+i).
$$

Equal labels name the same vertex. The published rule requires $b_i+i\le2n$ in the ordinary case and $b_i+i\le2n+1$ with $b_i+i\ne2n$ in the hooked case. Compatibility requires $b_i+i\ne a_j$ for distinct selected indices $i,j$. This submission concerns precisely those triangles and replacements. Free translations, reflections, other base triples, and alternative labelings from Skolem-type sequences are outside its scope. Both the 2012 paper's examples attributed to Rosa and the 2025 paper's Type (k) construction also use other triples. [Dyer et al., Definitions 2.8–2.9](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=6) · [Dyer et al., Lemma 3.1](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=10) · [Dyer et al., §3.4](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=13) · [Alkasasbeh, Dyer and Shalaby 2025, §3.11](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf#page=20)

The pair using the largest position cannot pivot, so zero appears. The unmoved triangles meet at zero. In a moved triangle the label $i$ occurs in that triangle alone, since it lies in $[1,n]$ and every other low label is zero or a different selected index. A vertex that belongs to just one triangle is a non-cut vertex. Thus every block with three cut vertices must contain the single hub zero.

## Question 1 under the displayed operation

Let $P_n$ be the number of unlabelled cacti achievable by these pivots and $U_n$ the total number of unlabelled triangular cacti of order $n$. Root a pivot image at the vertex with label zero. In any block away from the root the parent vertex is a cut vertex, so at least one of the two child vertices is a leaf of the block–vertex incidence tree. Remove that private child and collapse the triangle to an edge between its parent and its other child. When both children are leaves they can be exchanged by an isomorphism, so the choice has no effect on the rooted type.

As a result, after retaining the root triangles, the off-root pieces at their other vertices are ordinary unlabelled rooted trees. Conversely, expanding each ordinary tree edge into a triangle with its own new leaf gives exactly the rooted cacti with the stated leaf condition. This provides an upper bound for conventional pivot images, since the shape condition alone does not impose the arithmetic of a Skolem pairing.

Let $Y(z)$ count ordinary unlabelled rooted trees by vertices, and let $F(z)=Y(z)/z$ count them by edges. The multiset of root subtrees gives

$$Y(z)=z\exp\left(\sum_{j\ge1}Y(z^j)/j\right).$$

For a direct bound at $x=1/3$, use the height-limited series $Y_h$. The plane-tree series $A(y)$ satisfies $A=y+A^2$ and dominates $Y_h(y)$, since forgetting the order of children is surjective. For $0\le y\le1/9$ the iteration of $a\mapsto y+a^2$ from zero is bounded by $(6/5)y$, since $(6/5)^2y\le1/5$. Consequently

$$
\sum_{j\ge2}\frac{Y_h(x^j)}j
\le\frac65\left(\frac{x^2}{2}+\frac{x^3}{3(1-x)}\right)=\frac4{45}.
$$

The power series $\log3=2\sum_{j\ge0}(1/2)^{2j+1}/(2j+1)$ gives $\log3>1+1/12+1/80>1+4/45$. Starting with $Y_0(x)=x$, the multiset recurrence now gives $Y_{h+1}(x)\le x\exp(1+4/45)<1$ whenever $Y_h(x)\le1$. By monotone convergence $Y(x)\le1$ and $F(z)\le3$ for $0\le z\le x$.

Each root triangle carries an unordered pair of these ordinary trees. In the triangle-count variable its series is

$$Q(z)=\frac z2\bigl(F(z)^2+F(z^2)\bigr).$$

The full rooted envelope consists of a multiset of such triangles, giving the series $H(z)=\exp(\sum_{j\ge1}Q(z^j)/j)$. Since $Q(z)\le6z$ on $[0,x]$, we have $H(x)\le(1-x)^{-6}=729/64$. Therefore $P_n\le(729/64)3^n$. Forgetting the root can only reduce the number of types.

For the denominator let $R_n$ be the number of unlabelled vertex-rooted triangular cacti of order $n$, including the single root at order zero. The root is incident to a multiset of triangles with unordered pairs of rooted pieces. In block-count notation the resulting series is

$$
R(z)=\prod_{j\ge1}(1-z^j)^{-c_j},\qquad
c_j=[z^{j-1}]\frac{R(z)^2+R(z^2)}2 .
$$

The coefficient $c_j$ uses only $R_0,\ldots,R_{j-1}$, so this is an exact recurrence. This is the classical rooted count in Leroux's Eq. (51), with vertices replaced by blocks. The checker computes it by both truncated products and logarithmic differentiation, obtaining $R_{26}=8{,}447{,}553{,}316{,}546>3^{27}=7{,}625{,}597{,}484{,}987$. [Leroux 2004, Eq. (51) and Propositions 3.8–3.9](https://arxiv.org/html/math/0401001v1#S3.SS2)

For any $u>26$, take a triangle at a new root and attach the roots of an arbitrary $26$-block cactus and an arbitrary $u$-block cactus to its two other vertices. Their sizes distinguish their roles, so $R_{u+27}\ge R_{26}R_u$. The starting orders $27,\ldots,53$ cover every residue modulo 27 and each has at least one rooted cactus. Set $\lambda=R_{26}^{1/27}>3$. For all $n\ge27$, the repeated construction gives $R_n\ge\lambda^{n-53}$. Each unlabelled cactus with $n$ blocks has at most $2n+1$ vertex-rooted versions. It follows that

$$
\frac{P_n}{U_n}\le
\frac{729}{64}(2n+1)\lambda^{53}\left(\frac3\lambda\right)^n
\longrightarrow 0.
$$

## Question 2 and an explicit family

The printed question asks for a collection covering windmills with $n/4$ “pivots”. Taking this to mean $n/4$ off-hub triangles, as in the paper's pendant terminology, consider the following seven blocks. The numbers here are vertex identifiers.

$$
(0,1,2),\ (0,3,4),\ (3,5,6),\ (1,7,8),\ (2,9,10),\ (5,11,12),\ (6,13,14).
$$

The first and third blocks are disjoint and each has three cut vertices. The displayed pivot would require a common zero vertex in both, which is impossible. At vertex 0 the graph has two hub triangles and five off-hub triangles. For $d\ge5$, add $d-5$ triangles at vertex 1 and $3d-2$ triangles at vertex 0, using two fresh vertices each time. The original cut vertices remain cut. The result has precisely $4d$ blocks, of which $d$ are off hub, and retains the obstruction. Thus even the collection of every Skolem sequence of the requested order cannot cover the family with this operation.

### Triangular snakes

Remove the private low vertex $i$ of each pivoted triangle and represent its remaining edge by the arc $b_i\to b_i+i$ on high offsets. Sources are distinct and arcs strictly increase, so each component has one sink. No source is a slot of an unmoved triangle. Connectivity forces each component's sink to be a slot on an unmoved triangle, since these are the only remaining connections to the zero hub.

For a triangular snake the block–cut tree is a path. At most two blocks contain zero, and the pivoted blocks occur in at most two paths away from those blocks. Each path has its sink at the unmoved end and follows its arcs toward that sink. The sum of its selected indices telescopes to a difference of high offsets, at most $2n$ even when the upper endpoint is $2n+1$ in the hooked case. All the selected indices together therefore sum to at most $4n$. There are at least $n-2$ distinct selected indices, whose sum is at least $(n-2)(n-1)/2$. This exceeds $4n$ for $n\ge11$.

The finite replay checks all ordinary or hooked pairings and relevant pivot choices through order 10. It uses the necessary parity conditions $n\equiv0,1\pmod4$ for ordinary pairings and $n\equiv2,3\pmod4$ for hooked pairings. These follow since the sum of the slot positions and the sum $\sum_i i$ differ by $2\sum_i a_i$, and the hooked substitution adds one to the slot sum. It finds a snake exactly at orders $1,\ldots,5$ and records one compatible witness for each. Moulton proved graceful or near-graceful labelability for triangular snakes. The thesis and 2025 paper ask about a broader Skolem-type approach. [Moulton 1989](https://combinatorialpress.com/ars/vol28/) · [Alkasasbeh 2021, Chapter 5](https://files01.core.ac.uk/download/491343147.pdf#page=143) · [Alkasasbeh, Dyer and Shalaby 2025, §4](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf#page=22)

## Question 3 and the stable configuration count

Fix a hub, $v$ vanes, and $m$ off-hub triangles, allowing several successive attachments away from a vane. A vane is determined by an unordered pair of rooted triangular cacti, one at each of its two non-hub vertices. If the pair has total weight $j$ counting only off-hub triangles, the number of possibilities is

$$
b_j=[z^j]\frac{R(z)^2+R(z^2)}2 .
$$

Delete the plain vanes. The remaining shape is a multiset of the positive-weight vane types. At weight $m$ it has at most $m$ decorated vanes, so it can be padded to any $v\ge m$. At a fixed $v$, this is a bijective encoding for the marked hub. For $v\ge m+2$, the hub has degree $2v$, and each other vertex has degree at most $2(m+1)$, since it belongs to at most one hub vane and at most $m$ other blocks. The hub is therefore intrinsically determined. The same encoding counts the unmarked graphs for each such $v$.

The stable configuration series $C(z)$ is the Euler transform of the positive-degree coefficients of the vane-pair series.

$$
C(z)=\prod_{j\ge1}(1-z^j)^{-b_j}.
$$

Its coefficients starting at $m=0$ are $1,1,4,11,38,119,409,1373,4764$. The 2012 paper gives the four types at $m=2$, and the 2025 paper gives the eleven at $m=3$. The formula applies at arbitrary $m$ using the classical rooted counts, and the stable unmarked interpretation follows from the degree bound. [Dyer et al. 2012, §3.1](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=10) · [Alkasasbeh, Dyer and Shalaby 2025, Figure 2](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf#page=7) · [Leroux 2004, §3.2](https://arxiv.org/html/math/0401001v1#S3.SS2)

The exact stabilization threshold is $v=m+1$ for $m\ge2$. At $v=m+1$ the hub can tie with another vertex only if they belong to the same triangle and all $m$ off-hub triangles are incident to the other vertex. Then the two fans each have $m$ plain petals beside their common triangle, and exchanging the hubs is an automorphism. Forgetting the marked hub therefore merges no types. At $v=m$, begin with one triangle on hubs $x,y$, attach $m-1$ plain petals at each, and attach one more triangle at an outer vertex of an $x$-petal. Both $x$ and $y$ have $m$ incident blocks. Their rooted graphs differ because $x$ is incident to two blocks containing another cut vertex, whereas $y$ is incident to just one. The two markings count separately in $C$ and give the same unmarked graph. All marked configurations still fit at $v=m$. Thus stabilization fails there.

In fact, at $v=m\ge2$ the unmarked count is exactly $[z^m]C(z)-1$. For $m\ge3$ there cannot be three vertices in $m$ blocks each. In the incidence tree the subgraph on those three vertices and all $2m$ block nodes is a forest, so their total number of incidences is at most $2m+2<3m$. For two candidate hubs, if their block sets are disjoint, they account for every block. The two equal fans must then meet at one outer vertex and can be exchanged. If the hubs share a block, the union of their two fans accounts for all but one block. The last block attaches either at the third vertex of the shared block, preserving symmetry, or at the outside vertex of a petal, giving precisely the asymmetric example above. These exhaust the possible mergers of markings. For $m=2$ the direct four-block census below gives three unmarked graphs and four marked types.

### Exact unmarked counts for any number of vanes

One can count the unmarked graphs even when several inequivalent vertices could serve as the hub. For fixed $v\ge1$, subtract the number of unlabelled cacti having **no** vertex in exactly $v$ blocks from the unrestricted count $U_{m+v}$. The following formal power series compute that subtraction. Each coefficient uses finitely many terms.

Let $S(z)$ count branches rooted at a vertex with one parent block outside the branch. Every vertex must avoid incidence with exactly $v$ blocks. Let

$$
B(z)=\frac z2\bigl(S(z)^2+S(z^2)\bigr),\qquad
E(y,z)=\exp\left(\sum_{j\ge1} y^jB(z^j)/j\right).
$$

Here $B$ describes one child triangle. The exponent of $y$ in $E$ counts the number of child triangles at the root. The parent contributes one incidence in a branch and zero at the root of the whole cactus. Therefore the series for branches and for vertex-rooted whole cacti are

$$
S=E(1,z)-[y^{v-1}]E(y,z),\qquad V=E(1,z)-[y^v]E(y,z).
$$

The incidence tree has vertices of two kinds, graph vertices and triangle blocks. In any tree each node except the center has a unique first edge toward the center. Here the center is either a node or an edge. If it is an edge its two ends have distinct kinds, so the endpoint of graph-vertex kind can be chosen as the distinguished center node. This gives an isomorphism-invariant center node in all cases. Pair every other node with its first edge toward that center. Thus the unrooted series equals the vertex-rooted plus the block-rooted series minus the incidence-edge-rooted series. The block-rooted contribution is $z(S^3+3S S(z^2)+2S(z^3))/6$, from an unordered triple of branches. The incidence-edge-rooted contribution is $S B$, from a distinguished corner and an unordered pair at the other two corners. The series for unrooted cacti avoiding incidence $v$ is consequently

$$
A_v(z)=V(z)+\frac z3\bigl(S(z^3)-S(z)^3\bigr).
$$

The answer for an unmarked $v$-vane windmill with $m$ off-hub triangles is $U_{m+v}-[z^{m+v}]A_v(z)$, counting a graph once however many eligible hubs it has. This specializes the block-tree counting method to forbidden incidence. The replay compares the result at every $1\le v\le n\le8$ with literal enumeration of the unlabelled graphs, and checks both sides of the stabilization threshold through $m=12$. [Leroux's unrestricted count](https://arxiv.org/html/math/0401001v1#S3.SS2)

## Replay

Run `python -S -B audit.py` from this directory. The checker independently grows the full rooted incidence catalogue through eight triangles, checks the rooted and unrooted counts, and checks the stable configuration count literally through $m=4$. It also tests each pivot choice through order eight, checks the remaining two snake orders, and verifies the padded obstruction for $5\le d\le40$. The analytic arguments above give the all-order statements. [Checker](audit.py) · [Replay record](verification.json)

Proof and replay code contributed by `flash631`. The replay generates its inputs from the stated definitions.

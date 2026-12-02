# Many decorated triangular cacti at every large order

Let $N$ count triangle blocks. There is an absolute constant $C>0$ such that, with $G(N)=\exp(C(\log N)^{2/3})$, every sufficiently large integer order $N$ supports at least $\exp(N/G(N))$ pairwise nonisomorphic triangular cacti with maximum degree at most $G(N)$ and at least $N/G(N)$ cut vertices. Each has a graceful labeling when $N\equiv0,1\pmod4$ and an almost-graceful labeling when $N\equiv2,3\pmod4$. The reciprocal-sum proof leaves $C$ and the starting order unspecified. [Degree and count rates](RATE.md)

A second estimate starts at the explicit threshold $N=18{,}496$. At every order from there on, it supplies at least $3^{\sqrt N/204}$ such graphs with maximum degree at most $310\sqrt N$ and at least $\sqrt N/136$ cut vertices. [Additive cap and both every-order arguments](ADDITIVE.md)

For any $\varepsilon>0$, a finite prime-square menu gives a fixed degree bound and a positive constant $c$ such that a set of orders of natural density at least $1-\varepsilon$ supports at least $\exp(cN)$ such graphs at each large covered order. The density is taken among integer orders. At each covered order the exponential estimate counts distinct unlabelled graph types. [Order-density proof](ADDITIVE-DENSITY.md)

## Local switches and fan counts

For every $n\ge4$ with $n\equiv0,1\pmod4$, this construction gives at least $3^{n-2}/2$ pairwise nonisomorphic decorated triangular snakes at each order below.

| Order | Labeling | Maximum degree |
|---|---|---:|
| $13n+2$ | Almost graceful | 56 |
| $25n+4$ | Graceful | 108 |

For each old block with a nonzero parent, independently move either of two groups of three new triangles. A move changes the attachment sites and preserves all vertex labels and edge differences. The old cut-vertex path is recoverable from the high-degree vertices, and its reflection is the only possible ambiguity in the count. Every output retains at least $n-1$ cut vertices. [Local switches and counting proof](LOCAL-TRADES.md)

A separate use of the same product makes fan counts selectable on a given gracefully labeled cactus. At each of at least $\lceil(r+2)/5\rceil$ identified nonzero vertices, one may choose any count in $\{0,6,\ldots,6k\}$ independently, where $r$ is a positive multiple of four with $9r+4\le n$. The root receives the rest of the new triangles. [Selectable fan counts](PROGRAMMABLE.md)

## Replacing the extreme triangle at fixed multipliers

Any gracefully labeled $n$-triangle cactus has a triangle containing the edge of difference $3n$. Replacing its inflation by one finite tile changes the output order to $tn+h$. For each $s=3,4,5,6$ and $t=2s+1$, the verified tiles realize all $h\in[0,s]$ with $h\equiv s\pmod2$. This includes zero-cap orders $9n$ and $13n$. The old cut vertices remain, and the unchanged blocks retain their scaled incidences. The three-cell palette itself forces $h\le s$. A shifted variant that tries to start from an almost-graceful input while keeping the old interior bands has an exact offset-sum obstruction. [Extreme-triangle tiles and limits](EXTREME-TILE.md)

## Base inflation and the cap

Let a triangular cactus with $n\ge1$ blocks have a graceful labeling. Root its block–vertex incidence tree at the vertex labeled zero. Each old triangle has one parent vertex and two child vertices. Choose an integer $k\ge1$, and put $s=3k$ and $t=6k+1$. Retain the old graph and, for each old triangle, attach $t-1$ bare triangles at its parent. Finally identify the old root with the zero vertex of a separately labeled $k$-block triangular cactus, called the cap. The result has $N=tn+k$ blocks.

- For $k\equiv0,1\pmod4$, any gracefully labeled cap gives a graceful result.
- For $k\equiv2,3\pmod4$, take a near-gracefully labeled cap. Its vertex labels lie in $[0,s+1]$ and its differences are $[1,s-1]\cup\{s+1\}$. If the cap omits vertex label $s$, or if the old labeling omits vertex label $1$, the result is almost graceful. Here this means distinct labels in $[0,3N+1]\setminus\{3N\}$ and edge differences $[1,3N-1]\cup\{3N+1\}$.

In particular, a regular windmill of $k$ bare root triangles always supplies a cap. This gives an ordinary or hooked simultaneous fan expansion of every gracefully labeled core, in the right residue class for its final order. Either customary cap type can also contain its own cut vertices.

## Offset permutation

Use an ordinary Skolem pairing of order $k$ in the ordinary case and a hooked one otherwise. The pair $(p_i,q_i)$ has difference $i$, and the pairs partition the positions $1,\ldots,2k$ or $[1,2k-1]\cup\{2k+1\}$, respectively. The triples $(a,b,c)=(i,k+p_i,k+q_i)$ satisfy $a+b=c$ and partition

$$T=[1,s]\quad\text{or}\quad T=[1,s-1]\cup\{s+1\}.$$

These triples also give a windmill cap via $(0,b,c)$. An independent cap labeling is enough for the construction below. [Skolem's ordinary existence theorem](https://doi.org/10.7146/math.scand.a-10490) · [O'Keefe's hooked existence theorem](https://doi.org/10.7146/math.scand.a-10624)

Let $S=\{0\}\cup T\cup(-T)$. Define a permutation $P$ fixing zero and use the following six-cycle for each triple:

$$-a\ \to\ -c\ \to\ -b\ \to\ a\ \to\ c\ \to\ b\ \to\ -a.$$

The successive differences are $-b,a,c,b,-a,-c$. Thus $u\mapsto P(u)-u$ also permutes $S$. In the ordinary case $S=[-s,s]$. In the hooked case it replaces the two endpoints $\pm s$ of that interval with $\pm(s+1)$. These replacements exchange the endpoint residues modulo $t=2s+1$, so $S$ is a complete system of representatives modulo $t$ in both cases.

## Vertex labels and incidences

For each rooted old triangle $(z,x,y)$, use one triangle for every $u\in S$ with labels

$$(tz,\ tx+u,\ ty+P(u)).$$

The $u=0$ triangle retains the old incidences, with every old vertex label multiplied by $t$. A nonroot old vertex receives its full cell $tx+S$ exactly once as a child. The cell's center $tx$ is the original vertex and its other labels belong to new private vertices. All cells are disjoint, since their offsets are distinct representatives modulo $t$. Further triangles at an old vertex share the center only.

Ordinary nonroot cells start at $t-s=s+1$, or higher. In the hooked case, the only intersection of the first possible nonroot cell $t+S$ with $[1,s+1]$ is $s$. All later cells lie above this interval. This proves cap compatibility under either hypothesis and identifies the exact collision at $s$ if both the hooked cap contains label $s$ and the old graph contains label $1$. All nonroot cells are positive. In the hooked case their greatest possible value is $t(3n)+s+1=3N+1$. The cell for old label $3n$ omits offset $s$, all other cells lie below $3N$, and the cap is below $3N$. The ordinary bound is $3N$.

## Edge differences

The three families in the inflated triangle use each offset in $S$ once because $u$, $P(u)$, and $P(u)-u$ each run through $S$. Changing an old edge's orientation preserves this multiset, since $S=-S$. The offset size is smaller than $t$, so absolute differences for an old edge of length $d$ are exactly $td+S$. Ordinary bands $d=1,\ldots,3n$ partition $[s+1,3nt+s]$, and the cap supplies $[1,s]$.

In the hooked case the lower band at each internal boundary uses $td+s+1$ instead of $td+s$, and the next band uses $td+s$ instead of $td+s+1$. The two adjacent bands therefore keep both boundary values exactly once. The union of all bands is

$$\bigl([s,3nt+s-1]\setminus\{s+1\}\bigr)\cup\{3nt+s+1\}.$$

Adding the cap differences $[1,s-1]\cup\{s+1\}$ yields the required spectrum. The differences of each old triangle sum to twice its largest difference. Thus $3n(3n+1)/2$ is even and $n\equiv0,1\pmod4$. Now $N\equiv k$ if $n\equiv0\pmod4$ and $N\equiv3k+1$ if $n\equiv1\pmod4$. These are the claimed ordinary or hooked cases.

## Independent templates for the added fans

The same construction permits $k$ different gracefully labeled $n$-triangle templates $G_1,\ldots,G_k$, one for each six-cycle. Choose another gracefully labeled $n$-triangle cactus $G_0$ as the central graph. Root every graph at its zero vertex. Require only that every parent label in a template also occurs as a vertex label of $G_0$. The graphs can have different shapes, parent counts and child-label sets.

Scale the labels of $G_0$ by $t$ and keep its triangles as the center rows. For the $j$th Skolem triple $(a_j,b_j,c_j)$ put $\Sigma_j=\{\pm a_j,\pm b_j,\pm c_j\}$. For each rooted triangle $(z,x,y)$ of $G_j$, include the six rows $(tz,tx+u,ty+P(u))$ with $u\in\Sigma_j$. Every row attaches at an existing center by its parent label. Its two offsets are nonzero and each of its child cells contributes those offsets once when the child is first created in $G_j$. Distinct offsets in $S$ represent distinct classes modulo $t$, so templates use mutually disjoint private labels and also avoid the center labels. The resulting fan at the center $tz$ gains six triangles for every block with parent label $z$ in any template.

Both $P$ and $P-\mathrm{id}$ permute each $\Sigma_j$, and $\Sigma_j=-\Sigma_j$. Every $d\in[1,3n]$ occurs once in each template. Regardless of the orientations of those edges, the $j$th group of rows supplies exactly $td+\Sigma_j$, and $G_0$ supplies $td$. The bands are therefore the same as in the single-template proof. Their vertex range and top hole are unchanged.

In the hooked case, the only possible cap collision is still at $s$. It comes from the unique cycle containing $-s-1$ and its template's child label $1$. Thus a cap using label $s$ is compatible exactly when that particular template omits label $1$. The center and all other templates may contain label $1$. Taking $G_0=G_1=\cdots=G_k$ gives the original simultaneous fan expansion.

## Snake inputs and scope

Moulton's theorem supplies a gracefully labeled old snake for each $n\equiv0,1\pmod4$. These two residues give both near-graceful residues at $k=2$ and both graceful residues at $k=4$. A fixed number of vertices meets only a bounded number of triangles in the switched families, by the degree bounds above. Their orders satisfy the product relation $6N+1=(6n+1)(6k+1)$. [Moulton, 1989, publisher record](https://combinatorialpress.com/ars/vol28/) · [Statement recorded by Dyer et al., 2012](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=2)

## Scope and replay

Complete permutations from Skolem sequences and products of difference systems are classical. Donovan and Grannell also use additive permutations to enlarge Skolem-type sequences and obtain hooked sequences. The argument here uses the signed hooked set as representatives modulo $6k+1$ to control the edge differences and vertex labels in a graph. It allows an independent cap and treats decorated subfamilies of the more general question posed by Alkasasbeh, Dyer and Shalaby. [Abrham and Kotzig, 1981](https://doi.org/10.1016/0012-365X(81)90214-4) · [Rogers, 1988](https://doi.org/10.1016/0012-365X(88)90001-5) · [Donovan and Grannell, 2018](https://doi.org/10.26493/1855-3974.1098.ca0) · [Decorated-snake question, 2025](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf#page=22)

The modular reduction in #3773 gives a finite range to check at each fixed number of cut vertices. The families here keep bounded degree as their cut counts grow. Rosa's conjecture in full remains open. [Fixed cut-count reduction, #3773](https://github.com/Okidoki9903/unsolved-science/pull/3773)

The graceful base hypothesis has a direct role. If the original differences omit $3n$, all bands $td+S$ omit $t(3n)$ because their offsets have absolute value less than $t$. The cap is too small to supply this required difference. Thus the same uniform offsets cannot be applied directly to an almost-graceful base.

Run the replays from this directory. They use the Python standard library.

~~~sh
python -I -B check.py
python -I -B check_trades.py
python -I -B check_program.py
python -I -B check_additive_orders.py
python -I -B check_additive_density.py
python -I -B check_extreme_tile.py
~~~

The product replay checks 56 complete labelings and detects three invalid compositions. The switch replay covers 1,440 cases across ten factors, including a repeated-parent branch and recovery of the old spine from the graph. The selectable-fan replay checks 79 full labelings across both template windows, and separately checks 243 profiles for the snake isomorphism count. The additive-cap replay checks complete labelings and order arithmetic. The density replay uses exact rational products and finite CRT controls. The tile replay checks all 14 affine witnesses and 120 full compositions. The infinite order and rate estimates come from the written proofs. [Verification record](verification.json)

The Lean file proves sign symmetry, the two boundary exchanges, disjointness and the exact interval union for adjacent hooked bands. It also checks the first-cell cap intersection, the top vertex hole, separation of distinct offset residues, and the final integer inequalities for the tile bounds. The written proofs give the graph constructions and the analytic order estimates. [Lean arithmetic](HookedBands.lean)

# Skolem labelings for triangular cacti with a path of cut vertices

Every pure triangular snake has a labeling constructed directly from an ordinary or hooked Skolem pairing. Here a pure snake has $n$ triangles in a block path. Each adjacent pair of triangles shares one vertex, and successive junctions are distinct. The construction gives graceful labelings for $n\equiv0,1\pmod4$ and almost-graceful labelings for $n\equiv2,3\pmod4$. In the latter case the vertex labels omit $3n$ and the edge differences are $[1,3n-1]\cup\{3n+1\}$.

This answers the method question on p. 263 of Alkasasbeh, Dyer and Shalaby’s 2025 paper, interpreted with the necessary residue split. Moulton established existence for pure snakes in 1989. The construction here assigns one Skolem pair directly to every triangle and arranges those triangles into the block path. [Alkasasbeh, Dyer and Shalaby, 2025, p. 263](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf#page=22) · [Moulton, 1989](https://combinatorialpress.com/ars/vol28/)

For each pair $(p,q)$, the three intended edge lengths are $q-p,n+p,n+q$. Alternating endpoint moves place consecutive blocks along the path. Some residues place an exceptional triangle at a private vertex of an end block. The residue proofs establish exactly which labels are fresh and give direct certificates for the small orders. For example, order one uses pair $(1,2)$, and order two uses pairs $(1,2),(3,5)$ with gaps one and two and omits position four. [Order $4m$](pure/ZERO.md) · [Order $4m+1$](pure/ONE.md) · [Order $4m+2$](pure/TWO.md) · [Order $4m+3$](pure/THREE.md) · [Pure-snake checker](pure/check.py)

A pure snake can also carry **any number of additional triangles at any one prescribed joint**, at every feasible final order. For the fourth residue the proof gives explicit alternative placements of the final hooked pairs. [Arbitrary single-joint load](alternating/SINGLE-JOINT-THREE.md) · [End joints](alternating/END-LOAD-THREE.md)

## Cut paths and prescribed fans

**For hooked orders $4s-1$, every cut-path shape has an almost-graceful labeling for $1\le s\le13$ or $s\ge135$. Every shape with equal middle moves also works at every order in this residue.** For opposite middle moves, the large-order proof moves one terminal triangle and a band of late O’Keefe rows onto two earlier joints. The finite proof uses matching or integer checks through 51 triangles. The unrestricted opposite-middle orders from 55 through 535 lie outside these ranges. [Proof and replay](all-cut-paths-three/README.md)

**For hooked orders $4m+2$, every cut-path shape has an almost-graceful labeling when $0\le m\le11$ or $m\ge72$, at any maximum degree.** The first range ends at 46 triangles. The second starts at 290. Orders 50 through 286 in steps of four remain outside the unrestricted theorem. The proof uses exact finite matching, a finite calculation on two windows of letters, and six unbounded integer inequalities. [Proof and replay](all-cut-paths-two/README.md)

**Every triangular cactus whose cut vertices induce a path is graceful at every order congruent to 0 or 1 modulo 4, with no degree bound.** At $4m$ the proof uses the reversed Skolem and Davies pairings. Its choice of construction depends on whether the central move agrees with a neighbor. At $4m+1$ the two middle moves determine the repair in Bang’s pairing. The one-triangle graph has a direct labeling. Rosa’s conjecture for general triangular cacti remains open. [Complete $4m$ theorem](all-cut-paths-zero/README.md) · [Independent $4m$ checks](all-cut-paths-zero/independent/README.md) · [Complete $4m+1$ theorem](all-cut-paths-one/README.md)

| What is prescribed | Orders and scope | Proof and replay |
|---|---|---|
| The numbers of triangles added at any two original joints of a pure snake | Both counts are unrestricted at every feasible final order. The joints may be internal or at the ends. | [Two end fans](two-end/README.md) · [Arbitrary joints at $4m$](two-end/ARBITRARY-ZERO.md) · [Arbitrary joints at $4m+1$](two-end/ARBITRARY-ONE.md) · [Arbitrary joints at $4m+2$](two-end/ARBITRARY-TWO.md) · [Arbitrary joints at $4s-1$](two-end/ARBITRARY-THREE.md) |
| Every cut-path shape with maximum degree at most six | Every order. Graceful for $n=0,1$ modulo 4 and almost graceful for $n=2,3$ modulo 4. | [Order $4m$](density/ORDINARY-INDIVIDUAL.md) · [Multiples of twelve](density/degree-six/GRAFT.md) · [Order $4m+1$](prescribed/ONE.md) · [Order $4m+2$](density/degree-six-two/README.md) · [Order $4m+3$](density/degree-six/README.md) |
| Every cut path with maximum degree at most eight at $4s-1$ | All $s\ge1$. A finite proof covers $s\le49$, and the quarter criterion covers $s\ge49$. | [Finite proof and replay](density/degree-eight-three/README.md) · [Large-order construction](density/quarter-counts/QUARTERS.md) |
| The maximum vertex degree $\Delta$ at final order $4s-1$ | Every cut-path shape works if $s\ge6\Delta+1$. | [Growing maximum degree](density/quarter-counts/LINEAR-DEGREE.md) |
| The full multiset of cut-vertex degrees | For $N=n-1$, set $D$ to the largest run length and $T$ to the number of runs of length at least two. The fraction of missed unlabelled orders of these runs is at most $A(e^{-aN/D}+e^{-aT})$ for absolute $A,a>0$. | [Prescribed degrees and exact counting checks](density/prescribed-degrees/README.md) |
| Individual graphs with nearly equal run lengths | For an absolute $\delta>0$, if $\sum_j|\ell_j-r|\le\delta rp$ for some integer $r\ge2$, every ordering of the $p$ run lengths works once $n$ is sufficiently large. | [Every near-uniform graph](density/prescribed-degrees/README.md#near-uniform-graphs-at-all-sufficiently-large-orders) |

## Prescribed cacti and one-triangle attachments

Every triangular cactus of order $4m+1$ whose cut vertices induce a path and whose maximum degree is at most six admits a graceful labeling from a Skolem pairing. This allows every choice of pendant positions in this class. The degrees of the cut vertices determine the lengths of the endpoint runs, and the labeling accommodates every resulting sequence of runs of length one or two. [Prescribed order-$4m+1$ theorem](prescribed/ONE.md)

An attachment at a joint of a pure snake creates one vertex in three triangles. A private-vertex attachment in an internal block instead creates a triangle with three cut vertices and keeps maximum degree four. Here the order includes the added triangle.

| Type of attachment | Prescribed positions proved | Final orders covered |
|---|---|---|
| At a joint | Every joint | All final orders with a joint to decorate. [Ordinary orders](joints/ORDINARY.md) · [Order $4m+2$](joints/TWO.md) · [Order $4m+3$](joints/THREE.md) |
| At a private vertex | Every block, including both ends | All final orders $n\ge2$. [Order $4m$](private/ZERO.md) · [Order $4m+1$](private/ONE.md) · [Hooked orders](private/HOOKED.md) |

Two additional triangles can also share any one old private vertex at every final order $4m$ or $4m+1$ with $m\ge1$. This includes both end blocks. [Repeated private attachments](private/repeated/README.md)

Two or three additional triangles may attach to any prescribed multiset of joints at every order where the starting snake has a joint. The same joint may be chosen more than once. At order 190 a specified four-joint graph defeats the two original hooked tables in both directions. Changing the placement of their unit-gap triangle gives an explicit labeling of that graph. [Two attachments at ordinary orders](joints/TWO-JOINT-ZERO.md) · [Three attachments at ordinary orders](joints/THREE-JOINT-ORDINARY.md) · [Two and three attachments at order $4m+2$](joints/SPARSE-TWO.md) · [Two attachments at order $4m+3$](joints/two-near-three/README.md) · [Three attachments at order $4m+3$](joints/three-near-three/README.md)

## Unbounded loads on alternating joints

Number the joints of a pure snake along its length. Choose any subset of the odd-numbered joints or any subset of the even-numbered joints. Each chosen joint may receive any number of new triangles. In the table, the final order includes those additions.

| Final order | Where the chosen joints may lie | Proof |
|---|---|---|
| $0$ modulo $4$ | A bare end, a middle move with the repeated letter, or at most $2m+1$ cut vertices at order $4m$. Among shapes with joints of one parity, the uncovered fraction decreases exponentially. | [Basic construction](alternating/ALTERNATING-ZERO.md) · [Both ends](alternating/ALTERNATING-REPEAT.md) · [Two placements in Davies’s pairing](alternating/ALTERNATING-DAVIES.md) |
| $1$ modulo $4$ | Anywhere, including the end joints | [Ordinary construction](alternating/ALTERNATING-JOINTS.md) |
| $2$ modulo $4$ | Anywhere, including the end joints | [Hooked construction](alternating/ALTERNATING-HOOKED.md) |
| $3$ modulo $4$ | Any number of joints of one parity, including both end joints | [All common-parity loads](two-end/same-parity-three/SAME-PARITY.md) · [Earlier internal-joint construction](alternating/INTERNAL-PARITY-THREE.md) |

## Cut-path shapes without a degree bound

Let $F_n$ be the fraction of **unlabelled** $n$-triangle cacti whose cut vertices induce a path that admit the graceful or almost-graceful labeling for their order. The endpoint words give a counting measure on compositions of $n-1$. Together the four residue theorems give $F_n=1$ for every $n\ge539$. The earlier quantitative estimates below also apply in the stated smaller ranges. [Measure and ordinary-order proofs](density/README.md)

| Order | Fraction covered as the order grows |
|---|---:|
| $4m$ | $F_{4m}=1$ for every positive $m$. [Unrestricted cut paths](all-cut-paths-zero/README.md) |
| $4m+1$ | $F_{4m+1}=1$ at every order. [Unrestricted cut paths](all-cut-paths-one/README.md) |
| $4m+2$ | $1-F_{4m+2}=O(e^{-cm})$. [Relocation at a repeated joint](density/RELOCATED-TWO.md) · [Earlier two-pair comparison](density/DENSITY-ONE-TWO.md) |
| $4s-1$ | $F_{4s-1}=1$ for $1\le s\le13$ or $s\ge135$. Twelve occurrences of each letter in each quarter still suffice at intermediate orders. [Unrestricted cut paths](all-cut-paths-three/README.md) · [Quarter-count proof](density/quarter-counts/QUARTERS.md) |

At every order $4m$, the labelings also cover all cut-path shapes of maximum degree six. [Orders divisible by twelve](density/degree-six/GRAFT.md) At $3\nmid m$, every distribution of $k\le m-20$ joint pendants works. [Prescribed ordinary shapes](density/ORDINARY-INDIVIDUAL.md)

At final order $4m+1$, every distribution of $k$ extra triangles at the joints of a pure snake works when $3k<4m-20$. Several added triangles may share the same joint. For instance, at order 401 this covers every distribution of up to 126 extra triangles. [Deterministic proof](density/README.md#a-deterministic-guarantee-for-arbitrarily-distributed-pendants)

At order $4s-1$, every distribution of $k$ extra triangles at joints works if $3k<4s-34$. If the two middle moves differ, $k<2s-17$ suffices. Every cut-path shape of maximum degree six is covered at every order $4s-1$. [Finite degree-six proof and replay](density/degree-six/README.md) [Prescribed positions and the degree-six bound](density/LINEAR-AND-DEGREE.md)

## Many branching triangles at degree four

At every order $n\ge1680$, there are at least $2^{n/168-6}$ pairwise nonisomorphic triangular cacti of maximum degree four, each with more than $n/168-6$ triangles containing three cut vertices. They are graceful for $n\equiv0,1\pmod4$ and almost graceful for $n\equiv2,3\pmod4$. Each branch comes from attaching a triangle at the private vertex of a different internal snake block. The construction allows independent choices of one site in each of a sequence of two-site slots. Removing the leaves of the tree of triangle blocks recovers the internal snake path, whose degrees before leaf removal identify the chosen sites up to reversal. [Four-residue construction and count](branching/ALL.md)

At order $n=4m$ with $m\ge60$, one can also prescribe any two distinct sites $1\le i<j\le\lfloor m/2\rfloor$ on the snake before adding two triangles. Simultaneously reflecting both sites gives the corresponding result at the other end. [Two prescribed sites](branching/TWO-SITES.md)

## Exponentially many decorated snakes with a path of cuts

Let $n=4m+r\ge1$, with $0\le r\le3$. There are at least $2^{\max(0,\,\lfloor(m-1)/2\rfloor-1)}$ pairwise nonisomorphic $n$-triangle cacti with maximum degree at most six and at least $\lceil(n-1)/2\rceil$ cut vertices. When there are cut vertices they induce a path. The graphs have graceful labelings when $r=0,1$ and almost-graceful labelings when $r=2,3$. In the latter case the labels lie in $[0,3n+1]\setminus\{3n\}$, and the edge differences are exactly $[1,3n-1]\cup\{3n+1\}$.

Write $A=\lfloor m/2\rfloor$ and $B=\max(0,\lfloor(m-1)/2\rfloor)$. The constructions give the following separate bounds. The linked proofs include the small-order witnesses. For $n=2$, use the triangles $(0,1,4)$ and $(0,2,7)$. [Small certificates](small.json)

| Order | At most degree six | At most degree eight | Construction |
|---|---:|---:|---|
| $4m$ | $2^B$ | $2^A$ | [Skolem’s pairing and nested intervals](ZERO-THREE.md#graceful-order-4m) |
| $4m+1$ | $2^B$ | $2^A$ | [Bang’s pairing and nested intervals](ONE.md) |
| $4m+2$ | $2^B$ | $2^B$ | [O’Keefe’s pairing and nested intervals](NEAR2.md) |
| $4m+3$ | $2^{\max(0,B-1)}$ | $2^B$ | [Hilton’s pairing and nested intervals](ZERO-THREE.md#almost-graceful-order-4m3) |

## Why the choices give different graphs

A Skolem pair $(p,q)$ prescribes the three edge differences $q-p,n+p,n+q$. Order the pairs by decreasing $q$. Realize each as a triangle on an interval of width $n+q$, with its third label placed $q-p$ from an endpoint. At each stage move one endpoint inward. The other one is the only vertex shared with the preceding graph. The proofs choose left and right moves and third labels so that every new vertex label is fresh.

For each run of $\ell$ moves in the same direction, the retained endpoint belongs to exactly $\ell+1$ triangles. These endpoints are all the cut vertices. Consecutive runs meet in one transition triangle, which gives the path on the cut vertices. Reading its degrees recovers the run lengths up to reversal. The fixed beginning or end of each word, or a distinctive pattern of short and long runs, rules out two different words representing the same graph. Runs of length at most two give degree at most six and at least $\lceil(n-1)/2\rceil$ cut vertices.

At interior vertices of the cut path an optional extra triangle attaches at that vertex alone. Either end can also carry an extra triangle beside the usual end triangle. Thus the degree-six family consists of triangular snakes with selected pendant triangles. The move words specify the available pendant patterns.

## Scope of the decorated families

Alkasasbeh’s thesis also asks about triangular snakes with pendant triangles. The prescribed results and the binary constructions give the families covered here. Rosa’s conjecture for arbitrary triangular cacti remains open. [Alkasasbeh, 2021, Chapter 5, Problem 2](https://files01.core.ac.uk/download/491343147.pdf#page=143)

Each triangle here comes directly from one Skolem pair at the target order. The related fan-inflation proposal uses products with smaller labeled cacti and additive caps. [Fan inflation proposal](https://github.com/Okidoki9903/unsolved-science/pull/3783)

## Replay

Run `python -I -B check.py` from this directory for the standard-library replays. They check the pure and decorated constructions, the prescribed run and attachment positions, the exact edge labels and Skolem pair inventories, and finite controls for the density proofs. Run `python -I -B private/hooked-verify.py --finite-through 479` for the 28,800 small hooked private-vertex placements. The unbounded integer replays use z3-solver 4.13.3. Run `python -I -B private/odd-proof.py` for the 250 private-vertex queries at order $4m+1$, `python -I -B private/hooked-proof.py` for the 1,861 hooked private-vertex queries, `python -I -B joints/prove_tail3.py` for the 15 terminal cases of the one-joint construction at order $4m+3$, and `python -I -B branching/prove_two_sites.py` for the 254 private two-site queries. The multiple-joint proofs use `python -I -B joints/two_joint_zero_proof.py`, `python -I -B joints/three_joint_zero_proof.py`, and `python -I -B joints/sparse_proof.py` for two counterexample queries each. At order $4m+3$, run `python -I -B joints/two-near-three/certify.py` for the 24 two-attachment queries, or `python -I -B joints/three-near-three/verify.py` for the 124 three-attachment queries. Each replay includes a separate coverage check. For the exceptional internal-joint word at orders $7$ and $11$ modulo $12$, run `python -I -B alternating/parity3_exception.py`. The new single-joint replays and their exact arithmetic commands are listed in [the fourth-residue theorem](alternating/SINGLE-JOINT-THREE.md) and [its endpoint proof](alternating/END-LOAD-THREE.md). The unrestricted order-$4m$ replay is `python -I -B density/ordinary_density_one.py`. Run `python -I -B private/repeated/verify.py` for the repeated-private proofs at the two ordinary order classes and `python -I -B density/density_one_two.py` for the pairing exchange at order $4m+2$. Run `python -I -B density/density_one_three.py` for the two hooked pairings at order $4s-1$. The [earlier eight-layout proof](density/SIX-NORMALS-TWO.md) gives a separate rational Gaussian estimate. The unrestricted $4m$ proof uses `python -I -B -O all-cut-paths-zero/verify.py --large`. Its [optional independent check](all-cut-paths-zero/independent/README.md) reconstructs literal coordinates separately. The [hooked quarter-count proof](density/quarter-counts/QUARTERS.md) gives its construction and orbit-count checks. Its degree-eight finite bridge uses `python -I -B -O density/degree-eight-three/verify.py`. The full cut-path theorem at $4m+1$ has separate [equal- and opposite-center replays](all-cut-paths-one/README.md). For the two-fan integer proofs run `python -I -B two-end/verify_all.py`. The prescribed-degree replay is `python -I -B -O density/prescribed-degrees/check.py`. For the finite degree-six proofs run `python -I -B density/degree-six/check_small.py` for the 20 matching censuses and `python -I -B density/degree-six/critical.py` for the hooked collision checks. At $4m+2$ the degree-six proof uses exact matching for $m=0,\ldots,10$, integer certificates or residual matching for $m=11,\ldots,21$, and a uniform construction for $m\ge22$. Its [four replay commands](density/degree-six-two/README.md#replay) cover all three ranges. The Lean file verifies representative label separation inequalities. [Checker](check.py) · [Verification record](verification.json) · [Lean arithmetic](NestedBounds.lean)

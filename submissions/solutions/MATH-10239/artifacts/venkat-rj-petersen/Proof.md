# Every abelian lift of the Petersen graph has an 8-cycle or a 16-cycle

Let each oriented Petersen edge carry a label in an abelian group, with opposite labels on opposite orientations. In the lift, traversing an edge from $u$ to $v$ with label $a$ carries $(u,g)$ to $(v,g+a)$. For every such labeling the lift contains a simple cycle of length 8 or 16. In particular, connected finite regular abelian covers of the Petersen graph cannot be counterexamples to the Erdős–Gyárfás conjecture. [Problem 64](https://www.erdosproblems.com/64)

Exoo previously used an eight-edge theta in the Petersen graph to bound the girth of abelian lifts by 16. A girth bound on its own allows a shortest cycle of length five or six. The certificate below forces one of two specified lengths even in the presence of shorter cycles. [Exoo, *Voltage Graphs, Group Presentations and Cages*](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v11i1n2/pdf)

**Two sufficient witnesses.** A simple base 8-cycle whose oriented labels sum to zero lifts to a simple 8-cycle. Now take three distinct, internally disjoint paths $A,B,C$ with the same endpoints $s,t$, whose lengths sum to eight. Direct them from $s$ to $t$ and call their label sums $a,b,c$. If these are pairwise distinct, the closed lifted walk
$$A B^{-1} C A^{-1} B C^{-1}$$
is a simple 16-cycle. Indeed, start at $(s,0)$. The three copies of $s$ before closure have coordinates $0,a-b,c-b$. The three copies of $t$ have coordinates $a,a-b+c,c$. Each triple has distinct coordinates. Each path is traversed twice between distinct copies of its endpoint $s$. Reading both traversals from $s$ to $t$, their coordinates at any interior vertex differ by the same nonzero translation. Different paths have disjoint interiors. These observations rule out every possible repetition before the walk closes. Thus avoiding a simple 16-cycle requires at least one of $a-b,a-c,b-c$ to vanish for each such theta.

**Finite certificate.** Number the outer pentagon by $i=0,\ldots,4$, the spokes by $(i,5+i)$, and the inner star edges by $(5+i,5+((i+2)\bmod5))$. Orient each edge from smaller to larger vertex. Translating the group coordinates separately at each base vertex makes the labels on a spanning tree zero without changing the lift up to isomorphism. Use all five spokes and the four consecutive outer edges from 0 to 4. The remaining six edge labels are arbitrary. Each path sum is therefore an integer row of length six applied to those labels.

The [checker](check.py) enumerates simple base 8-cycles, giving 15 rows, and eight-edge thetas, giving 30 clauses, each with three alternatives for a zero row. At a branch with assumed zero rows $r_1,\ldots,r_d$, every signed sum $\sum e_i r_i$ with coefficients in $\{-1,0,1\}$ is zero in the group. If a base 8-cycle row is such a sum, the branch closes. Otherwise take the first theta whose three alternatives are all absent from these signed sums, and branch on each alternative. Replacing a row by its negative preserves its zero condition. This computation uses neither division nor reduction modulo a chosen integer, so it applies unchanged to groups with torsion and to infinite abelian groups.

All 29 leaves close by an 8-cycle. The tree has 43 nodes and depth four. Exhaustiveness of this last step uses the three-way disjunction at each visited node. Recognizing only the specified signed sums is sufficient since every leaf supplies a positive integer identity. Run `python3 check.py` to reproduce the certificate. The argument concerns this base graph and abelian lifts; the full conjecture remains open.

## Finite extension to the nonabelian group S3

For the six-element permutation group, every connected regular Petersen lift also has an 8-cycle or a 16-cycle. This is a separate finite enumeration. Choose the nine spanning-tree voltages to be the identity by changing fiber coordinates. The six oriented chords then have exactly 46,656 assignments. A lift is connected exactly when its chord voltages generate S3. Simultaneous conjugation relabels each fiber, so a witness for one assignment applies to its conjugates. Left multiplication acts transitively on each fiber, so depth-first enumeration from the identity above each base vertex suffices.

Of the 46,656 normalized assignments, 918 yield disconnected lifts. The checker finds a simple 8-cycle for 44,826 connected assignments. The other 912 have no 8-cycle and have a simple 16-cycle. These counts describe labeled assignments. Several can represent the same graph. Run `python3 s3.py` to regenerate the counts and check the witness edges and distinct vertices in each of the 7,623 connected conjugacy classes.

## Extension to larger classes of Petersen covers

A [sharp 32-cycle bound](low-degree/Proof.md) treats all abelian lifts above one-, two-, and three-sheeted Petersen covers. It includes regular groups with an abelian subgroup of index up to three.

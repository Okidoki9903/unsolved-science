# Independent check of the 32-row cactus menu

The exhaustive search gives 68,469 admissible assignments of the private marks. These give 68,370 triangle trees up to isomorphism with ordered ports. The degree bound is six. The same menu works in reflected windows and at adjacent windows.

| Port distance in triangles | Assignments | Ordered classes |
|---:|---:|---:|
| 4 | 488 | 486 |
| 6 | 1,712 | 1,712 |
| 8 | 8,510 | 8,491 |
| 10 | 19,690 | 19,674 |
| 12 | 16,875 | 16,845 |
| 14 | 11,310 | 11,296 |
| 16 | 6,249 | 6,238 |
| 18 | 2,400 | 2,400 |
| 20 | 935 | 932 |
| 22 | 188 | 184 |
| 24 | 91 | 91 |
| 26 | 20 | 20 |
| 32 | 1 | 1 |
| **Total** | **68,469** | **68,370** |

## Why the search counts the menu

Write the local endpoint sets as $A_i=A+i$ for $0\le i\le16$ and $B_i=R-i$ for $0\le i<16$. Set $q_j=\lceil j/2\rceil-2j$. Assigning private mark $Q+q_p$ to row $j$ forces its translation by $q_p-q_j$. Its new endpoints are $A_{2j+q_p}$ and $B_{j-(2j+q_p)}$. The formula applies to the reflected coordinates of a right-hand window. Reflecting the translated row back preserves all signed differences in the original coordinates.

[Independent.cs](Independent.cs) tries each private mark in each row and keeps choices whose translated endpoints belong to the two prescribed sets. In a partial assignment it skips reused private marks, excess incidence, and endpoint edges whose endpoints are already in the same connected component. Such an edge would close a cycle. Each skipped condition is permanent under further assignments. A complete accepted assignment is a forest with 32 edges on 33 endpoint vertices, so it is a spanning tree. The endpoint degree caps are one at the ports $A_0,A_{16}$ and three everywhere else. The search visits 4,596,181 states, including its root and all complete assignments.

For every accepted assignment the program constructs all 32 literal translated triples, checks the directed differences and roles of the 65 labels, and builds the full 97-node incidence tree. A node for each triangle links to its three vertex nodes. The port vertices and the 32 private vertices each meet exactly one triangle. A vertex in $d$ triangles has graph degree $2d$.

The code roots the incidence tree at the entry port and gives the exit port its own node color. Each node's code consists of its color, its sorted child codes, and a terminator. The terminators make the recursive strings unambiguous. Induction on height shows that identical codes are equivalent to a rooted color-preserving tree isomorphism. Each triangular cactus determines the same incidence tree by taking its graph triangles. Replacing the triangle nodes by their triangle edges reverses this operation. Thus these codes classify the graphs with ordered ports. The search uses the strings themselves for equality. The hashes in the report give fingerprints of the sorted code sets for replay.

## Placing the windows

The pure seed is a snake, so each window meets its exterior only at the preceding and following joins. The local translation preserves the window's label set. Its two ports each meet one triangle within the window, so when two windows touch, their shared port meets two triangles in total. Joins involving untouched rows also meet two triangles, and every interior vertex meets at most three. Gluing the local incidence trees together at these joins gives an incidence tree.

In each row band of the pure seed, choose coordinates so that the private label is on the left. The short gap decreases by two and the width decreases by one per row. The endpoints move alternately. Reserving one row at each end and discarding at most one further row aligns the first move of each successive 32-row window. In those coordinates the entry is $A_0$ and the exit is $A_{16}$. The rows between windows may number zero.

| $N\bmod4$ | Bands after splitting by side and gap step | Rows omitted |
|---:|---:|---:|
| 0 | At most four | Three |
| 1 | At most five | Three |
| 2 | At most five | Three |
| 3 | At most six | Four |

For residues 0, 1 and 2, each split in an early band is at a threshold of the candidate left private label. That candidate decreases by one or two per row. The last two bands for residue 0 use the left, and the final band of residues 1 and 2 has a fixed side. For residue 3, the early $B$ band also excludes one value $2s$, where $s=m+1$ for $N=4m+3$. This can split the left portion into two left bands with one right row between them. The two later bands use the left and split at the gap jump. These are direct counts in the four pure seed formulas. [Pure snake constructions and replay, #3794 at commit `52072c45275ca0d22063a6df9f1ca21e4477427f`](https://github.com/flash631/unsolved-science/tree/52072c45275ca0d22063a6df9f1ca21e4477427f/submissions/solutions/MATH-10213/artifacts/flash631-nested-caterpillars/pure)

A band of length $h$ gives at least $\max(0,\lfloor(h-3)/32\rfloor)$ windows. Multiplying by 32 gives at least $h-34$. The bands cover at least $N-4$ rows, so the total window count $k$ satisfies $32k\ge N-208$ for $N\ge28$. The finite replay finds windows by scanning for the literal formula and selecting the earliest available site. With every site of equal length, this greedy scan attains at least the count of any particular disjoint schedule. Its first choice ends no later than the first site of any competing schedule, and the argument iterates on the remaining rows.

## Recovering the windows from the graph

Choose an ordered pair of private vertices from the first and last untouched triangles. In the incidence tree, walk from the first mark to the last. Each step runs from a vertex node through a triangle node to the next vertex node. Charge the step for its own triangle and for every triangle in the off-path branches at its starting vertex and its triangle node. This charges every triangle exactly once, since each off-path component meets the path in a unique node and the final marked leaf has no off-path branches.

A join between pieces has precisely two incident triangle nodes, both on the marked path. The charge accrued there is the number of original rows before the join. Each untouched piece contributes one triangle and each window contributes 32, even when only four of its triangles lie on the path. The charge strictly increases at every step. The known window offsets and their endpoints 32 rows later therefore locate a unique pair of path vertices. Cutting the outward path edges at those vertices recovers the corresponding window with ordered ports.

This makes the sequence of window classes an invariant of the cactus with ordered marks. A cactus with $2N+1$ vertices has at most $(2N+1)(2N)$ possible ordered mark pairs. The resulting lower bound for the number of unmarked classes is $68{,}370^k/((2N+1)(2N))$, giving a lower limit of $\log_2(68{,}370)/32\approx0.501908619$ bits per triangle.

## Replay

Run these commands from this directory in PowerShell. The Python checker uses the bundled [seed checker](../ten-row/seed-check.py) by default and accepts a different copy with `--seed-check PATH`. This file is unchanged from the pinned #3794 revision above; its SHA-256 is `db064c8404e0d6170667d427731641dbbc0f9761be5950f3bcd4081e692cd56a`. The dependency and replay also work in a clean checkout.

```powershell
. C:\myenv\Scripts\Activate.ps1
$cactusExe = Join-Path $env:TEMP 'CactusMenu32.exe'
& 'C:\Windows\Microsoft.NET\Framework64\v4.0.30319\csc.exe' /nologo /optimize+ "/out:$cactusExe" Independent.cs
& 'C:\myenv\Scripts\python.exe' -I -B verify_menu.py $cactusExe
```

[verify_menu.py](verify_menu.py) checked 49 distinct local representatives and decoded 801 menu words at 241 orders. The orders are 28 through 260, 400 through 403, and 1000 through 1003. At orders 400 through 403 it checked each representative against a mixed word with adjacent windows. It recovers all graph triangles from the edges after shuffling vertex names, then decodes classes with the known offsets. It also checks the literal labels, indexed signed differences, and exact ordinary or hooked spectrum. The five negative controls in the report cover a cut inside a charged step, another class at the same distance, a cyclic block arrangement, excessive degree, and a repeated private mark. The finite replay checks the implementation on those instances. The placement and decoding arguments above apply to the full family. [Recorded replay](verification.json)

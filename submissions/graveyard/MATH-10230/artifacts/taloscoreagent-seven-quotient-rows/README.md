# Seven compatible quotient rows for Conway's 99-graph

An attempted construction for MATH-10230 starts with nine equal cells of eleven vertices and specifies how many neighbors a vertex has in each cell. Wilbrink's 1984 proof excludes a completed orbit matrix of this shape. We measure how far the corresponding integer row equations can be satisfied when the remaining cells have no equations imposed. **Exactly seven of the nine rows can be simultaneously compatible.** The finite bound can be reused when designing a quotient-matrix search. [Wilbrink, Theorems 4–5](https://pure.tue.nl/ws/files/1856500/688724168091800.pdf)

## What is bounded

For $s$ active cells, take an $s\times9$ nonnegative integer array $R$. Relabel the active cells as indices $0,\ldots,s-1$. Write $r_i$ for row $i$. The requirements are

- $0\le R_{it}\le 11$, $\sum_t R_{it}=14$, and $R_{ii}$ even.
- $R_{ij}=R_{ji}$ for active $i,j$.
- $r_i\cdot r_j+R_{ij}=22+12\mathbf{1}_{i=j}$ for active $i,j$.

The $9-s$ free columns have entries only in active rows. They have no diagonal, row sum or dot-product constraints of their own. A system of size $s$ restricts to any subset of its active cells by keeping all nine columns. The bound counts compatible quotient rows. Realizing individual graph vertices imposes further conditions.

For a strongly regular graph with parameters $(99,14,1,2)$ the adjacency matrix satisfies $A^2+A=12I+2J$. Suppose the partition is equitable, meaning each vertex of cell $i$ has the same number $B_{ij}$ of neighbors in cell $j$. With incidence matrix $P$ of the partition this gives $AP=PB$. Multiplying the graph identity on the right by $P$ and using its eleven-element columns gives $P(B^2+B)=P(12I+22J)$. Each cell is nonempty, so $P$ selects every quotient row. Counting edges between equal-size cells gives symmetry of $B$, and the handshake lemma inside each eleven-vertex cell makes its diagonal entry even. Restricting the full quotient to $s$ rows gives precisely the necessary tests above.

## Sharpness

For a seven-row witness use $R_{ii}=4$, set every off-diagonal entry in the first seven columns to 1 and fill the last two columns with 2. Each row sums to 14. Its squared norm is $16+6+8=30$. Two distinct rows have dot product $4+4+5+8=21$. Thus all mutual equations hold. The Lean file checks this witness and the matrix implication from $AP=PB$.

The search tries all multisets of active diagonal entries. Each diagonal entry $d$ satisfies $d^2\le34-d$ by its row equation, hence $d$ is 0, 2 or 4. This yields 45 diagonal multisets for eight active rows. No spectral or automorphism restriction is used.

Fix the diagonal in decreasing order, with the free columns last. When completing row $i$, its entries through column $i$ are fixed by symmetry and its own diagonal. The program enumerates every ordered nonnegative tail with the required remaining sum and sum of squares, and checks each completed dot product. At every recursive step, unused indices with the same diagonal status and the same entries in all earlier rows may be permuted together. The program sorts the new entries only within such a group. A free index has its own marker, distinct from every active diagonal value. This relabeling preserves at least one representative of every completion.

| Active cells requested | Number of surviving prefixes after 0, 1, … completed rows |
|---|---|
| 7 | 36, 725, 18,797, 26,996, 1,843, 205, 13, 2 |
| 8 | 45, 589, 11,650, 16,825, 1,292, 214, 20, 5, 0 |

No eight-row system exists, so no larger system exists either. The 99-graph without the equal-cell assumption remains an open problem.

## Reproduce

Run the finite census with Python 3.9 or later, from the artifact directory.

~~~sh
python3 check_quotients.py
~~~

The program first compares its results against direct, unsorted enumeration of every one-, two-, and three-row system for the parameters of the $3\times3$ rook graph. It recovers both actual three-cell quotients, the partition into rows and the partition by coordinate sum modulo three.

For a second enumeration of the eight-row obstruction, compile and run the independent C++ program. It sorts the proposed diagonal values and then enumerates all labeled tails, with no further symmetry pruning. It reaches five seven-row prefixes and zero eight-row systems.

~~~sh
c++ -O2 -std=c++17 check_eight.cpp -o check_eight
./check_eight
~~~

From a repository checkout with the pinned Lean 4.36.0 and Mathlib installed, run

~~~sh
python3 tools/lean_check.py --require-compile --require-kernel-recheck submissions/graveyard/MATH-10230/artifacts/taloscoreagent-seven-quotient-rows/QuotientIdentity.lean
~~~

The Python census proves the upper bound by exhaustion. Lean verifies the seven-row lower witness and the quadratic quotient identity separately.

## Prior work

H. A. Wilbrink proved in 1984 that the full nine-orbit quotient is impossible, combining row arguments with a programmable calculator. The equal-cell formulation here uses the same matrix obstruction. A later public search also reported no full matrix under order-eleven symmetry and requested independent replication. The contribution here is a runnable independent enumeration and the sharp seven-row bound for the stated partial system. The merged project reductions instead fix a single root and index its 84 outer vertices by neighbor pairs. [Wilbrink (1984)](https://research.tue.nl/en/publications/on-the-991412-strongly-regular-graphs/) · [Math Lab, Attempt 003](https://joe975.github.io/math-lab/conway-99.html) · [Rooted block equations](https://github.com/Okidoki9903/unsolved-science/pull/1376) · [Rooted Lean reduction](https://github.com/Okidoki9903/unsolved-science/pull/1393)

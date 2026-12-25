# PHYS-0001: The cost of a staged private split on higher-rate hypergraph products

This screen tests a specific post-product weight-reduction scheme. First split each canonical X generator into a private tree of light checks. Extend each original canonical Z generator by the required parities on the new X-tree coordinates. Next split those extended canonical Z generators into their own private trees, allowing compensating X extensions. The original data support of each distinguished generator is partitioned among the tree vertices, with one new data coordinate per edge appearing once at each endpoint. The final generator sets are the corresponding split rows (possibly with added opposite-sector coordinates). We count needed qubits and test a commutation obstruction; we do not claim anything about general Clifford recovery, noncanonical generator mixing, shared trees, coning, or arbitrary weight reduction. No distance or threshold is computed.

## Exact overlap accounting

For a hypergraph product of two binary full-row-rank (3,B)-regular classical check matrices, let the classical block lengths be n1 and n2, and set P=n1*n2. The original quantum size is P*(1+9/B^2), the logical count is P*(1-3/B)^2, and both CSS sectors have 3P/B canonical rows of weight B+3. Within a canonical X check its B variable-variable sites and three check-check sites form a complete bipartite overlap graph K_{3,B}: every such pair is exactly the intersection with one distinct original Z check. This follows by writing the two coordinates of an X check as a check of factor one and a variable of factor two, and reversing that order for the Z check. It does not require a girth assumption.

When an X-tree edge cuts off x check-check and y variable-variable sites, any original Z check with exactly one of its two intersection sites on that side must gain the new X-tree coordinate. This is forced by summing its commutation equations on that side of the tree. Conversely this parity prescription solves the equations because each original Z commutes with the unsplit X row. There are exactly x*(B-y)+y*(3-x) such Z incidences. Equivalently the total number of added Z incidences from the X tree is the sum of distances between the assigned tree vertices over all edges of K_{3,B}.

An output tree with t pieces uses t-1 added data qubits. Counting the two check incidences of each private tree edge shows that reducing a weight-w check to weight at most six needs 4(t-1)>=w-6. Therefore on the two-stage procedure, the first-stage contribution of a tree is measured by

    4*(X-tree added qubits) + (total X-tree-induced Z incidences).

The eventual added data qubits are at least one quarter of the sum of these costs over X rows plus the original total Z weight in excess of six per row. Opposite extensions in the second stage can also destroy the weight cap on the X rows; the count is necessary, not sufficient.

## Exact tree calculation for low and intermediate row degrees

The dynamic program roots each tree. A vertex with x+y old sites and c children consumes x+y+c slots at the root and x+y+c+1 elsewhere. Each child branch adds its recursive optimum and the boundary cost 4+x*(B-y)+y*(3-x) using that branch's total old sites (x,y). Enumerating the child-site allocations and own-site counts gives the exact minimum across all finite trees: an empty leaf can be deleted and an empty degree-two vertex contracted, each strictly lowering cost. Therefore every child subtree of a reduced tree contains old sites and every child has fewer sites than its parent subtree; the recurrence terminates. The code independently sums the cost and checks all degrees on the returned minimizing tree.

For B=4 through 64, the computed lower bound excludes 15% at every degree in the stated symmetric model. The largest resulting rate upper bound over that finite range is 512/3557 (about 14.394%) at B=35. At B=10 the original rate is 49/109 (about 44.95%). The optimal cost is 34, achieved by two X auxiliaries and 26 added opposite-sector incidences per X check. The final rate upper bound is 2/17 (about 11.76%).

## Uniform bound at larger row degree

For any single check-check site at vertex v in the first-stage tree, the deficit below distance two incurred by variable-variable sites is at most

    2*(number at v) + sum of number at each neighbor of v
    <= 2*(5-deg(v)) + 5*deg(v) <= 25.

The first inequality uses that v has at least one check-check site and every neighboring vertex has degree at least one; deg(v)<=5. For each variable-variable site, the deficit below total distance six to the three check-check sites is at most the sum of those three separate deficits. Therefore the summed distance C is at least 6B-75. Also 4*(t-1)>=B-3. The minimum tree objective is thus at least 7B-78. Substitution into the staged overhead gives a final rate at most (B-3)^2/(7B^2-(243/4)B+9) whenever B>=65. This is strictly below 3/20: after multiplication by the denominator the needed difference is (1/20)B^2-(249/80)B-153/20, positive at 65 and increasing thereafter. Together the finite and analytic bounds exclude the entire symmetric range B>=4 for this specific staged scheme.

## Finite controls and a check for the asymmetric route

The symmetric (3,10) control has 981 data qubits and 441 logical qubits. Its exact first stage passes commutation and uses 540 X-tree auxiliaries, producing exactly 7,020 added Z incidences. Both stages together preserve k=441 and recover both original CSS row spaces by mixed auxiliary measurement in the zero-outcome convention. The explicit second stage needs a total of 3,897 data qubits and the X cap fails. Rank and commutation are checked, not inferred from the count.

An asymmetric (3,15) x (3,30) control starts at [[1020,720]], about 70.59%. Splitting the first factor's X checks first leaves more budget by the same counting bound, and the explicit second stage has 4,620 data qubits and preserves 720 logical qubits, about 15.58%. Nevertheless that first-stage choice cannot be completed by *any* private Z trees while keeping those X checks at weight six. For a Z row at the intermediate stage, join the two support sites of every saturated weight-six X row that it intersects. These intersections have size zero or two, because for each original X/Z overlap the first tree routes a unique path between the two sites. Each joined pair must be in one Z-tree vertex: separating it forces that saturated X row to gain a new data coordinate and exceed six. Thus any connected component with more than five sites blocks the second split. In this control all 100 intermediate Z rows have a connected 123-site component, and each needs splitting. This is a failure of the fixed weight-optimal first-stage choice, not a proof excluding all asymmetric inputs or all first-stage choices. The control is not a distance-certified code candidate.

## Replay and prior work

    python tree_budget.py | cmp - tree_budget.json
    python control.py | cmp - control.json

Standard-library Python only. The seed instances are deterministic, and all binary ranks, full CSS commutation and post-measurement stabilizer spans are checked directly. The symmetric rate bound is stronger than accounting only for the two independent private tree counts because the opposite-sector parities are forced. See [Tillich and Zemor for the underlying hypergraph product](https://arxiv.org/abs/0903.0566), [Sabo et al. for weight-reduction methods](https://doi.org/10.1103/PRXQuantum.5.040302), and [PR #4271 for the distinct private/shared splitting screens on published mitten codes](https://github.com/Okidoki9903/unsolved-science/pull/4271).

This is a supplement to [the existing mixed-degree private-splitting report](https://github.com/Okidoki9903/unsolved-science/pull/3998), whose rate-distance argument covers broader inputs under its distance hypotheses, and complements [the minimum-column-degree route](https://github.com/Okidoki9903/unsolved-science/pull/3701). The additions here are a distance-independent, exactly optimized rate screen for this symmetric staged subfamily and the finite saturated-check obstruction, not a replacement for either broader report.

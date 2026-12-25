# A terminal joint with many attached triangles at order 4s−1

Let a triangular snake have a prescribed end joint. Attach k further triangles at that joint with total order n=4s−1. For every s≥1 and every 0≤k≤n−2, the resulting cactus has an almost-graceful labeling directly from a hooked Skolem sequence.

The order counts triangles. Consecutive changes of an interval endpoint encode the cuts along the snake. A run of r=k+1 identical changes gives the selected joint its original two triangles and k additional triangles. The other changes alternate. Reversing this order handles either end. An endpoint load of n−2 gives a windmill; placing the triangles (0,n+p,n+q) for the pairs (p,q) of the hook gives its labeling.

Use the hooked pairing of [O'Keefe](https://doi.org/10.7146/math.scand.a-10624). Write a row as (width,short gap). Its three edge differences are width, gap and width−gap. The ordered rows are

| Row | Width | Short gap |
|---|---:|---:|
| A | 12s−2 | 4s−1 |
| Bᵢ, 1≤i≤2s−2 | 12s−3−i | 4s−2−2i |
| H | 10s−2 | 4s−2 |
| F | 8s−2 | 2s−1 |
| Dⱼ, 1≤j≤2s−3 | 8s−2−j | 4s−1−2j−2[j≥s] |
| C | 5s | 1 |

Take A as the full interval [0,12s−2]. To fit a new width, move the indicated endpoint inward and keep the other fixed. For an interval [L,R] of short gap g the third mark may be either L+g or R−g. The first endpoint move has size two. If this move is L, reflect the finished labeling about 12s−2. The skipped mark 1 then becomes 12s−3 as required.

**Long prefix or exceptional connector.** For 2s≤r≤4s−3, or r=2s−2, start with r left moves and alternate from R after that. Withhold C. Put u=L_H, mark A,H,F on the right, and mark all D on the left. Mark B on the left if its candidate is at most u+2s−1 and on the right otherwise. If r=2s−2, translate H and all subsequent intervals one unit to the left *before computing their marks*. In that case the B rows share their right endpoint. Interchange the last two B rows so that the new H uses the left mark of the original penultimate B. The original last B's left mark 2s−1 then occurs between the new H left mark 2s−2 and the next left mark 4s−2. All B right endpoints coincide with A's right endpoint. In both cases complete the construction from the final D private P with (P−1,P,P+5s−1). These are the three required differences of C. This new cut at P supplies the last singleton.

**Shorter prefixes.** For even r≤2s−4 start with r left moves, then alternate from R. For odd r with 3(r+1)≤2s start with r right moves, then alternate from L. Withhold F. Put u=L_H and δ=u−(s−1). Mark A and H on the right, all D and C on the left. In B take the left candidate exactly when it is at most 3s−1+δ and differs from 2s+δ. From the C private P attach (P−2s+1,P,P+6s−1), whose differences are the required values of F.

**Universal separation check.** The [arithmetic proof](end_load3_proof.py) checks these four prescribed interval formulas for *symbolic integers* s,r and row indices. For left prefixes the number of L moves among the first h letters is h for h≤r, otherwise r+floor((h−r)/2). For right prefixes it is zero for h≤r, otherwise floor((h−r+1)/2). Add one for an initial left move. In the late rows add 2s when withholding F, or 2s−1 when withholding C, accounting for the larger central move. With F withheld, the extra width loss before C goes right. Subtract the explicit unit translation on and after H for the exceptional connector. These operations give L for every row; R is L plus the tabulated width. The check compares every private with every endpoint and distinct-row private, checks the two new labels against all old ones, and checks bounds and the skipped mark. A one-unit move always introduces a fresh endpoint by nesting, and the two endpoints of the exceptional interchange were accounted for above. In each ordinary row the unchanged endpoint is the requested joint. At the final row P is a new joint because it was formerly private. Thus the prescribed graph is obtained as well as its differences.

Running `python -I -B end_load3_proof.py` with z3-solver gives 84 UNSAT answers (21 per branch).

**The remaining even loads.** Put r=2p−1≤2s−1 and begin with r right moves, followed by alternating left and right moves. For odd p omit F, C and the last D row (depth d=1). For even p≥6 omit F, C and the last two D rows (d=2). Use this construction for s≥7. The prefix ends at D with index 2s−3−d. The A and H privates are 8s−1 and 7s−p. Every retained D private is its left candidate. For Bᵢ the left endpoint is max(0,floor((i−2p+2)/2)). At H it is s−p, and at Dⱼ it is 3s−p+floor((j+1)/2).

Write (L,P,R) for the last prefix triangle. For d=1 add these triples in order:

1. (R, 2s−p+2, 4s−p+1), from row F.
2. (2s−p+2, 7s−p+2, 7s−p+1), from row C.
3. (7s−p+2, 7s−p−1, s−p+1), from the last D row.

For d=2 add:

1. (L, 4s−p+1, 10s−p−1), from the last D row.
2. (10s−p−1, 2s−p+1, 4s−p), from F.
3. (2s−p+1, 8s−p+3, 8s−p−2), from the penultimate D row.
4. (8s−p−2, 8s−p−1, 3s−p−1), from C.

The first anchor differs from the incoming cut at the last retained D. The remaining anchors each use a fresh vertex of the preceding triangle, so these cuts complete the alternating tail. Direct subtraction gives exactly the withheld edge triples. The prefix endpoints and forbidden hook lie in [0,s−p], [3s−p+1,4s−p−2], and [10s−p+d−1,12s−2]. In choosing the B privates, its low candidates decrease strictly and its high candidates increase strictly. The streams are disjoint since every low is less than 4s and every high exceeds 8s−1. Each B may therefore take its low mark if free, and its high mark otherwise. The [cap check](edge_caps_proof.py) rules out any index with both candidates blocked by an endpoint, fixed private or added mark. It also verifies that all fixed and added marks are distinct and avoid the hook. All 22 integer queries are UNSAT.

The first branches cover the even p=2,4 once s≥12, leaving only a finite set with s≤11. [The constructor](end_load3.py) explicitly rechecks every residual small choice using the two tables, and includes two literal exceptions at s=3 as well as all eight cases at s=1,2. Running `python -I -B end_load3.py` checks all 7,938 order/load pairs for 1≤s≤63. The number is exactly the sum of 4s−2 over these 63 orders. Each check reconstructs incidence, the hook and its complete sequence of positions, and every edge difference.

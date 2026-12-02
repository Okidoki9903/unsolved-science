# One pendant at any joint of a triangular snake, order 4s−1

For every s≥1, start with the (4s−2)-triangle snake, select any joint and add one triangle there. The resulting cactus admits an almost-graceful labeling. Its triangles come from a single hooked Skolem pairing. This note supplies the construction, a finite arithmetic test of the fifteen unbounded terminal cases, and a separate proof for the central joint.

Write n=4s−1. Number the n−2 joints from zero and use reversal to arrange that the requested joint has index b≥2s−2. For the argument below assume s≥20. The pairs are O'Keefe's, with the same row names as in the construction for a pure snake. In the notation (width, gap), A=(12s−2,4s−1), Bᵢ=(12s−3−i,4s−2−2i) for 1≤i≤2s−2, H=(10s−2,4s−2), F=(8s−2,2s−1), C=(5s,1), and the late rows are (8s−2−j,gⱼ) for 1≤j≤2s−3, where gⱼ=4s−1−2j−2[j≥s]. Their three differences are g, width−g and width. [O'Keefe (1961)](https://doi.org/10.7146/math.scand.a-10624) · [Explicit pairs on page 63](https://jims-a.org/index.php/jimsa/article/download/216/pdf#page=3)

## Noncentral joint

Keep A, all B rows, H and all but the last d late rows, with d between one and three. The terminal triangles handle those d rows plus C and F. Use [the coefficient table](tail3.json) to determine d: its entry contains exactly d+2 triangles. Its first key is s modulo three. For the second key let v=4s−4−b. Use v if v≤2, otherwise use 3 for odd v or 4 for even v. Each pair [a,c] inside the table denotes the label as+c.

Start from [0,12s−2]. Between adjacent retained intervals use the alternating right/left endpoint moves, doubling the move of index b whenever that repetition falls inside the prefix. The retained endpoint of a triangle is shared exactly once for each move, so a run of two identical moves creates one joint incident to three triangles. The jump from H to the late rows moves the left endpoint. For b≥2s−1 the first late interval is unchanged. Through H, the private labels are 8s−1 in A, 7s−1 in H, and, in Bᵢ, L+g if that value is at most 3s−1, otherwise R−g. Here L=floor(i/2) and R=L+12s−3−i on Bᵢ.

At late row j put k=2s+j−2. The left endpoint is

    L = 3s+floor((j−1)/2)+δ.

The correction δ is zero unless k>b and k−b is odd. In that event δ is +1 for odd b and −1 for even b. This counts the steps whose original left/right direction is reversed after the doubled move. The other labels on this row are L+gⱼ and L+8s−2−j.

The early B left privates decrease through [s+1,3s−1], and the selected B right privates increase through [8s,9s−3]. For the upper bound, writing dᵢ=2i−floor(i/2), a B right choice implies dᵢ≤s−2, while i+floor(i/2)≤dᵢ. All late left endpoints are at least 3s and at most 4s−1. The late right endpoints are at least 10s−2. Their private labels decrease strictly, since the gap drops by at least two and the left endpoint increases by at most one per unit step. The last such private exceeds every prefix left endpoint, as it is at the last (largest) left endpoint plus a positive gap. The first late private is 7s−3, below H's private. Thus the retained intervals have no collisions beyond their prescribed consecutive shares. The first two-unit move skips the forbidden vertex label 12s−3.

Append the triples specified by the table, in the displayed order. The first label of each triple is its anchor and the other two labels are fresh. The resulting labels, incidence and pair assignments have only fifteen arithmetic cases. The [integer checker](prove_tail3.py) verifies these cases for unrestricted s≥20 and b in the specified range. For each case it asks if any of the following violations can occur.

* A fresh terminal label leaves the allowed range, hits the hook, collides with any member of A or H, any indexed Bᵢ or late row, or any earlier terminal vertex.
* The anchor is outside the previous triangle, or it equals the preceding shared vertex at a move other than the designated repetition, including failure to repeat at the designated move.
* One of the omitted pairs has no terminal triangle with the required three differences. The numbers of omitted pairs and terminal triangles agree, and the original pairing has distinct gaps.

These are systems of linear integer inequalities, congruences and division by fixed positive integers. Their variables are s, b and one unrestricted prefix index. Z3 returned UNSAT for all fifteen disjunctions of violations. Thus this part of the proof uses a solver-checked finite case reduction. To replay it with the Python package `z3-solver`, run `python -I -B prove_tail3.py`. [Literal construction](near3.py)

## Central joint

Let b=2s−2, and put z=s−1. In both constructions B ends at this left label. Use the listed extra triangle at z as the pendant; its new vertices are distinct from the spine.

For s≢2 modulo 3, use the pure spine prefix A,Bᵢ,H, all late rows, C, with ordinary alternating motion throughout. The labels are those in the preceding section with δ=0, and C uses (4s−2,4s−1,9s−2). Attach F at z using (z,7s−2,9s−3). The first new label lies strictly between the largest late private 7s−3 and H's private 7s−1. A B right choice could attain 9s−3 only if i+floor(i/2)=s−2. For odd i this gives L+g=3s−1, which triggers the left choice. For even i this equation would require s≡2 modulo 3. Thus the second new label is also free.

For s≡2 modulo 3, withhold H and use the spine A,Bᵢ,F, all late rows, C, moving right first and then alternately. Insert H=(z,5s−3,11s−3) at the central joint. Use 4s−1 as A's private. F uses (z,3s−2,9s−3). In B choose L+g when it is at least 2s and differs from 3s−2, otherwise use R−g. In late row j take L=s−1+ceil(j/2), R=9s−3−floor(j/2), using R−gⱼ except when it equals 7s−2; then take L+gⱼ. Finally use C=(2s−2,2s−1,7s−2).

For this second case the early right endpoints are at least 11s−2 and the late right endpoints occupy [8s−1,9s−3]. The left endpoints are at most 2s−2. Ordinary B left choices lie in [2s,4s−4]; they exclude 3s−2, and the value 3s−1 is absent from the stream since dᵢ is always 0 or 2 modulo 3. The B right choice for 3s−2 is 9s−2. Other right choices have dᵢ≥2s−1, hence lie within [10s−3,11s−4]. The late right candidates increase strictly from 5s to 8s−4. The only one at 7s−2 occurs at j=(4s−5)/3 and its left alternative is 3s−1. These ranges separate the B and late privates, the two new H vertices, the remaining specials and all endpoints. Both central cases therefore have exactly the requested junction.

## Small orders and independent literal checks

At s=1,…,19 use the formula wherever it passes the literal test, and the [fifteen exceptional label tables](small3.json) on the remaining pairs (s,joint up to reflection). This covers all 361 small cases. Run `python -I -B near3.py` for 4,096 literal checks, covering every joint up to reflection at orders 3 through 255. The checker reconstructs every difference, the high hole, each underlying hooked pair and all consecutive shared vertices directly from the printed triangle prescription. Its counts distinguish the one joint of incidence three and recover its specified position. The finite samples and unbounded solver checks have separate entry points.

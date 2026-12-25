# Three more unrestricted hooked orders

Every cut-path triangular cactus with 90, 94 or 106 triangles has an almost-graceful Skolem labeling. These are the orders 4m+2 for m=22, 23 and 26. The all-repeated-middle proof applies whenever the middle move agrees with a neighbor. This proof covers the isolated middles. Combined with the preceding results it covers every m ≥ 21. [Repeated middles](REPEATED.md) · [Five preceding orders](FIVE-ORDERS.md)

## Which triangle to move

Normalize the old middle letters to LRL. Put c=2m and k=⌊(2m−1)/3⌋. A deletion at position p removes one or two copies from an equal run while retaining a copy. Grafting the same number of donor triangles onto the joint of that run restores the prescribed graph. The local windows and reciprocal crossing types have the meanings in the preceding proof. The new finite scan is performed at each actual order. [Crossing and donor tests](ISOLATED.md) · [C# scan](../Front39.cs)

| m | Permitted single grafts | Unresolved half types | Compatible ordered pairs |
|---|---|---:|---:|
| 22 | O-right at k−2 ≤ p ≤ m. Unexchanged O-left at m−2 ≤ p ≤ m. | 7 | 4 |
| 23, 26 | H-left at p ≥ k−3. O-right at p ≥ k−2. Unexchanged O-left at p=k−2. | 10 | 49 |

Positions are restricted to the two original windows. The bounds on O-right also apply when the orientation is flipped. At 22 both O-right orientations pass the individual donor inequalities. For O-left the original donor interval passes for each of the three actual positions and both unit choices when evaluated on the same old prefix walk. The four remaining pairs have the central pattern LLRLL. The paired-unit proof applies with the absence of RR imposed only at window starts between k−2 and m, the sites actually tested. [Central graft](FIVE-ORDERS.md)

At 23 and 26 the H-left, O-right and central single deletions use the preceding individual or interval inequalities. The remaining pairs use the same two-deletion alternatives as before. Their protected half has five old R letters beginning at p=m−3. If the old letter at c+2 is L, that run already supplies a permitted flipped O-right single graft. Thus the double deletion needs only the case with an old R at c+2. Old R at c+3 gives O-left with E-high. Old L at c+3 gives O-right with E-low. The shortened head count is k+2 or k respectively, and the opposite excess is 0 or 1. [Five-R argument and original counts](ISOLATED.md)

## Exact donor coordinates

Let X(t) count physical L before position t in the shortened word. All indices start at zero. The verifier uses one original integer walk F counting old R, with F(0)=0 and each increment 0 or 1. The d deletions remove old R. The old prefix corresponding to t ends at t+d when t>p and at t otherwise. Subtract the removed R letters from that prefix. The resulting count is X(t) for a physical reading with L equal to old R, and t−X(t) in the other reading. The original and shortened crossing conditions use these same counts throughout.

Write u for the O’Keefe macro’s left endpoint, H for the graft joint and J=u+8m+3 for the first late right endpoint. The fixed A and F private labels are 4m+2 and u+4m+1. E is either u+2m or J+1 as specified above. A donor at late position z has width W=8m+3−z and short gap g=4m−2z. A left joint can take (H+W,H+g) or (H+W,H+W−g). A right joint uses the corresponding negative signs. Both orientations preserve the differences g, W−g and W.

For ordered donor indices z₀ < … < z₍d−1₎ in 1 through 2m−2, set Dⱼ=X(c+2+zⱼ−j)−X(c+1+zⱼ−j). Each unit is the actual move that crosses an omitted row. Expanding back to unit width changes repeats this bit once for that omission, including when adjacent omissions repeat the same bit twice. If precisely e donors precede a retained late row i, put

    t = X(c+2+i−e) + D₀ + … + D₍e−1₎ − X(c+2).

Its low and high candidates are u+t+4m−2i and u+t+4m+3+i. Its gap exceeds the remaining width loss, so its low clears the final left endpoint and its high is below the final right endpoint. The lows strictly decrease from u+4m. The highs strictly increase from u+4m+3. The exact final endpoints are U=u+X(4m+1−d)−X(c+2)+ΣDⱼ and R=U+6m+4.

The supplied candidates assign selected late rows their lows and the others their highs. In the fixed-choice test all donor marks are distinct, above U and below u+10m+4. They must avoid A, E and F. A mark below R or above J clears the right rails in this band. With one omission, the skipped right label u+X(c+1+z)−X(c+2)+8m+3−z is also available when D₀=0. The ordinary early right rails start at or above u+10m+4. The hook and small unit use their skipped early labels. The test requires 2 ≤ u < 2m+2 and U < 4m+2 for the fixed marks.

Every retained late private must avoid every donor mark. A selected late low must also clear A, E, F and U. No late low can meet a late high by the disjoint ranges above. Let f=X(1) and let b be the small-unit bonus. At an early regular index i other than m put e=[i>m] and h=X(i)+f+eb. The early candidates are h+4m+1−2i and h+8m+5+i−e. Take the low if it exceeds U and avoids E, the donor marks and the selected late lows. Otherwise use the high if it exceeds J and avoids E and the donor marks. The early low stream strictly decreases and never exceeds 4m+1, so it also misses A, F and all late highs. The early highs strictly increase below the early right rails. Above J they clear every late private. These tests give a different vertex label at every required private vertex. [Fixed choices and exact verifier](recipes.py)

## The last double-left windows

Some candidates use the preceding O-left interval proof directly. Without its common-residue shortcut, one further conflict needs checking. An upper donor mark belonging to z could hit a retained late high whose switched low equals the lower donor mark belonging to y. The two equalities imply 3i=4m−z+2y. For every ordered pair z,y, including equal indices, inspect this unique possible i if it is integral and retained. Its high is given by the formula above. If it differs from H+8m+3−z the crossed marks cannot occur. Four individual donor sets suffice at 26. Its double-right branch uses the earlier interval with the original crossings.

At m=23 the double-left case has E-high, so both small-unit placements are available. If either interval passes with unchanged F, use it. A remaining failure must also have exhausted the proven single repairs in both readings. For a repeated pair of old letters at q, let A(i) be the shortened physical-left count after deleting one copy. In the unexchanged reading an eligible H-left RR must have, for each unit bonus b, an early K collision at some i with i+A(i)=A(c)+b−5 and 3i ≤ 2m−4. An eligible O-right LL or the O-left RR at k−2 must have an E-low collision at 2m−2i−A(c)+A(i)=b with 3i ≤ 2m−1. These are the single-graft tests already covered above. In the flipped reading any RR at q ≥ k−2 supplies E-high and an O-right graft. Impose these failures only where a single graft was proved usable. Finally p=m−3, the turned unit bonus is zero on the retained R run, and X(c+1)−X(k)=k+2. Therefore u−H=k+2−(X(p)−X(k)). Since p−k=5 the six possible values are 12 through 17. The checker verifies each value separately.

Run `python -I -B -O check.py recipes` from the parent directory. The C# program verifies the three window inventories. The Python program independently reconstructs the supplied raw graphs and checks the incidence pattern, hook and complete edge-difference inventory. It then asks Z3 whether every candidate can fail on the same prefix walk. Each branch must return UNSAT. The order of the recorded candidates has no role in the proof and the search which found them is unnecessary for replay. [Candidate data](candidate-recipes.json) · [Raw graph scorer](../direct.py)

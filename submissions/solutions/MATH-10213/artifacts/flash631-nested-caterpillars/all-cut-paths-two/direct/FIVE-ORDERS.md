# Five further hooked orders for cut-path triangular cacti

Every cut-path triangular cactus on 74, 86, 98, 102 or 114 triangles admits an almost-graceful Skolem labeling. These are the orders 4m+2 for m = 18, 21, 24, 25 and 28. The earlier proof already covers a repeated middle move at every order. This supplement treats isolated middles. [Preceding fixed-order bridge](ISOLATED.md)

Normalize the old middle to LRL. Set c = 2m and k = ⌊(2m−1)/3⌋. The front scan uses the original Hilton and O’Keefe crossing records to choose a deletion. The integer tests then verify the donor coordinates for that choice. [Window enumeration](../Front39.cs) · [Individual donor inequalities](isolated.py)

* At m = 18, 21 and 24, only an O’Keefe-right single deletion with p ≥ k−2 is needed. Among the two surviving half types there are zero compatible ordered pairs. In each physical orientation the individual-donor test excludes failure at every permitted p.
* At m = 25 and 28 the scanner allows Hilton-left deletions at p ≥ k, O’Keefe-left deletions without exchanging letters at m−2 ≤ p ≤ m, and the original O’Keefe-right window. Seven half types survive. Their four compatible pairs all give the central case below. The individual-donor inequalities cover the Hilton-left and O’Keefe-right branches. The original interval covers the O’Keefe-left branch.

## Two unit placements at the central joint

Both half excesses in a surviving pair equal two. Each half type passed the front test without exchanging letters for every representative. To reach this case the word must therefore fail in the flipped reading on both halves. An old RR in either allowed window would supply the O’Keefe-right front with E-high. Consequently every pair starting at k−7 through k+5 or at m−5 through m+1 contains at most one R in either orientation. The five middle letters are LLRLL by the earlier central argument. [Central construction](../THIRTY-NINE.md) · [Preceding finite proof](ISOLATED.md)

Let F(j) count the old R letters before j. A window condition is F(i+2)−F(i) ≤ 1, and the reverse reading has the same condition at the reflected pair. Delete the old L at p = c−2. Physical L is old R. Both the new central move and the macro move are physical R, so E-high works with either placement of the unit. The shortened prefix at t is F(t + [t > p]), where the bracket is 1 when its inequality holds. The graft joint is u−1. Test failure of the two donor intervals on this same original prefix walk, retaining the crossing conditions of both original halves. Their conjunction is UNSAT at both orders. Thus at least one placement admits the graft. [Integer replay](supplement.py)

## Original rail test at m = 18

The original necessary obstructions before large-order simplification are equations (1) through (4) in the isolated-middle proof. The checker imposes the original alternatives for both readings and both unit placements on a single prefix walk. It asks whether any required local crossing could be missing. [Original rail and K-switch equations](../ISOLATED.md)

For Hilton K-low, a late hit gives 2r + Sᵣ = 2m−1, so r ≤ m−1 and j = 2m−1−r ≥ m. Its switched high u+4m+2+3j exceeds the fixed B and F labels and every other late low already for m ≥ 4. It lies below the last right rail because its gap exceeds the remaining width loss. In the absence of a regular rail obstruction, failure therefore requires both a K-high collision and an opposite late hit whose switched high equals a selected early high. The direct query gives UNSAT at 18, establishing the crossing localization at that order.

Run `python -I -B -O check.py supplement` in the parent directory. It verifies the input hashes, all five window inventories, the original crossing test at 18, every admitted graft branch and the paired-unit tests. An unresolved branch or unknown solver result fails the replay.

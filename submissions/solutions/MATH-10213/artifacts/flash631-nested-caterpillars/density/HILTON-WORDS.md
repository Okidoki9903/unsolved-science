# Prescribed endpoint moves for the hooked order 4m+2

Let n=4m+2 and m≥30. Use the rows A, B, C, D, F, G of [Hilton's table](../pure/TWO.md). A binary word w of length 4m+1 specifies which endpoint moves at each transition. Complement the word if necessary to make the middle letter w[2m] equal to R. This is the large F-to-G move. Index letters from zero and rows from zero. The unlabeled cactus depends only on the run lengths of w up to reversal. Every composition of n−1 gives one such path of cut vertices, with cut degree twice its run length plus two. Distinct compositions modulo reversal give distinct graphs.

Let e be the left endpoint at F, let u be the number of L moves among the last 2m letters, and put U=e+u. Impose either of these two hypotheses.

* Every run has length at most two.
* In each of the first 2m prefixes of length i the number of L moves differs from i/2 by at most m/20. Also |u−m|≤m/20.

If U≤2m+2 the word works. If U≥2m+3 it still works unless there is a D row with i+Lᵢ=2m and Lᵢ+4m+1−2i≤U. This is an exact obstruction for these nested intervals and their two private-label choices. Either direction of the prescribed run sequence can be tried. [Construction and literal tests](words2.py)

## Label separation

Start on [0,12m+7]. Except the middle move, the width decrements are one, with an extra unit at the first move and at the move out of C. Thus e is the number of L moves before the middle plus the two corresponding bonus units, each 0 or 1. For C use the intermediate integer skipped by its outgoing two-unit move. The first move skips 3n or 1. In the latter case reflect the final labeling by x↦3n+1−x. The other private labels exceed one, as does C's low private when it is used: under both hypotheses a left move occurs in the first m−1 transitions.

Use A private 2m+3 if U≤2m+2, and 10m+4 otherwise. Use the F left private e+4m+1 and all G right privates. On B and D use the left private if it exceeds U and differs from the A private. Otherwise use the right private.

All B,D left candidates decrease strictly, and are at most 4m+1. The right candidates increase strictly. At the last D row the right candidate is R_F−2 or R_F−3. Indeed each unit decrease in width lowers the gap by two, and across C width falls by three while the gap falls by four. The G right privates increase from e+4m+3 to two below the smallest G right endpoint. The G right endpoints lie at or below e+8m+5. The early right endpoints are at least e+10m+5, and all left endpoints are at most U. The C private occupies a skipped endpoint below or equal to e, or above the smallest early right endpoint. The A candidate 10m+4 is in the open interval between the two right endpoint ranges: e≤(4m+2)/3+2 under the run condition and e≤21m/20+2 under the prefix condition.

It remains to place the B,D right choices above the G right endpoints. At row i their labels equal Lᵢ+8m+i+5 on B or Lᵢ+8m+i+4 on D. They are used only when Lᵢ+4m+1−2i≤U or when that candidate equals 2m+3.

Under the run condition, any h consecutive letters have at most (2h+2)/3 left moves. Therefore 3(e−Lᵢ)≤4m−2i+5 and 3u≤4m+2, since only the width-two move after C can still contribute an extra unit. In the first event 4m+1−2i≤e−Lᵢ+u, giving i≥m−1. The second event also gives i≥m−1. Hence 3(i−(e−Lᵢ)−1)≥5i−4m−8≥m−13>0. The chosen right label exceeds e+8m+5.

Under the prefix condition Lᵢ≥i/2−m/20 and U≤21m/10+2. Either event gives 3i/2≥37m/20−1. Then i+Lᵢ−e−1≥3i/2−22m/20−3>0. Again the chosen label is high enough.

All labels are now separated, except for the sole possible equality of A's high private with a forced B,D right private. B cannot reach 10m+4: on i≤m−2 we have Lᵢ≤(2i+2)/3+1 or Lᵢ≤i/2+m/20+1. On D the equality is exactly i+Lᵢ=2m. When U≥2m+3 the low A private is an occupied left endpoint, since the only low internal holes are 1 and possibly C's skipped low value, which is below 2m+3. If the identified D low private is at most U, it too is an occupied endpoint unless it is a skipped value. Its value is at least 3 on this row; to exclude C's hole in this case, note that i+Lᵢ=2m gives Lᵢ+4m+1−2i=3Lᵢ+1. At D, Lᵢ is at least the left endpoint immediately after C. This places the candidate strictly above C's skipped low value. The two rows would therefore force the same high label. This proves the criterion and determines where this particular nested construction fails.

## Density among unlabeled cut-path shapes

As m grows, at least 7/9−o(1) of all unlabeled cut-path shapes of order 4m+2 admit such a labeling. This is a statement about this family of shapes. It permits unbounded cut degree.

Take a uniform word normalized at its middle R. All 4m other bits are independent fair coins. Both the forward and the reversed prefix conditions above hold except with probability exp(−Ω(m)), by the elementary binomial tail bound and a union bound over the prefixes. Put X equal to the total number of left bits, ignoring the fixed middle. In either orientation U≤X+2. Thus failure in both orientations implies X≥2m+1 and a D equality in both.

Here are details of the joint probability estimate. In one direction write Sᵢ=i+Lᵢ. Beyond C, this strictly increasing process has independent fair increments 1 and 2. The same holds working inward from the other end of the word. Fix h=ceil(log m), and take a boundary segment of length floor(7m/4) at each end. Within each segment, begin at i=m and expose letters until reaching or crossing 2m−h. Except on an event of exponentially small probability, the level at m is below 2m−h and the stopping index is at most floor(7m/4)−h. These two assertions follow directly by binomial concentration at the two deterministic indices (the two extra contributions to Lᵢ are at most two). Discard the exceptional event. The stopped histories of the two directions use disjoint bits.

Reserve the next h bits in each boundary segment as its test window. For each stopped history the remaining distance d to 2m is h or h−1. Since the increments are positive, the next h bits decide whether 2m is hit. The exact probability is p_d=2/3+(−1/2)^d/3, from p₀=1, p₋₁=0 and 2p_d=p_{d−1}+p_{d−2}. Conditional on the histories and every bit outside the two test windows, the two windows are independent fair words. Therefore the conditional probability of a double hit is at most 4/9+O(2^(−h)).

Let X₀ count the left bits outside the two windows, plus h (the mean number inside them). Then |X−X₀|≤h, and X₀ is independent of the window contents conditional on the histories and remaining bits. The event X≥2m+1 requires X₀≥2m+1−h. Its latter probability is at most P(X≥2m+1−2h)≤1/2+O(h/√m), since X has the Binomial(4m,1/2) distribution and its largest point mass is O(1/√m). This inequality also applies with valid stopping imposed, by inclusion; it needs no conditioning approximation. Multiplying the two bounds yields a failure probability of at most 2/9+o(1).

Normalized words give a bijection to ordered compositions. Reversal fixes the middle R. Its palindromes account for only 2^{2m} of the 2^{4m} normalized words. Thus the same asymptotic proportion is valid among isomorphism classes. The 7/9 is a guaranteed lower bound and does not assert optimality.

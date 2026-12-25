# Limiting coverage of the nested Hilton construction

For n=4m+2 the proportion of cut-path isomorphism classes handled by the prescribed nested Hilton construction in at least one orientation tends to

$$1-\frac49\left(\frac18+\frac{\arcsin(1/3)}{4\pi}\right)=0.932425172447845\ldots.$$

Within this statement the pairing, the decreasing order of the interval widths and the two possible interior placements on each interval are fixed. Other constructions can label further graphs. The constant gives a lower bound for the fraction of shapes admitting almost-graceful labelings. It also gives the exact success rate for this particular construction.

## A crossing near one third of the word

Use the hypotheses and separation estimates in the [prescribed-word proof](HILTON-WORDS.md). Place a uniform random normalized word of length 4m+1 along a line, with the middle bit R. Forward and reverse orientations both have this normalization. Both prefix conditions hold with probability tending to one exponentially fast. Their failure has no effect on any limiting density below.

Write k=floor(4m/3). Let A and B be the numbers of left moves minus k/2 in the first and last k bits, respectively. Write C for the left moves minus half the number of free bits in the remaining middle segment. Then X=2m+A+B+C is the total count of left moves. The normalized sums (A,B,C)/sqrt(m/3) converge to three independent standard normal variables. This follows by the binomial central limit theorem on the three disjoint portions; their lengths differ by at most a constant when the fixed middle bit is omitted.

In the forward orientation a D candidate blocks the first-row high label precisely when Sᵢ=i+Lᵢ hits 2m. At D, Lᵢ is the number of left letters through i plus the two bounded bonus contributions. If the walk hits, its index i satisfies

$$i=4m/3-(2/3)A+o_P(\sqrt m).$$

Here o_P(sqrt(m)) means the error divided by sqrt(m) tends to zero in probability, and the estimate is asserted only on the hit event. To see it directly, put D₀=ceil(m^{3/5}). Binomial concentration at k−D₀ and k+D₀ puts the crossing between them with probability tending to one. On that interval the centered number of newly included or removed letters differs from its value at k by at most m^{2/5} except with probability tending to zero. A union bound over at most 2D₀+1 bounded-increment sums gives this estimate (each tail is bounded by 2 exp(−2m^{4/5}/D₀)). Thus Sᵢ=3i/2+A+o_P(sqrt(m)), proving the formula. On a hit the D low alternative equals 3Lᵢ+1=6m−3i+1, which is 2m+2A+o_P(sqrt(m)). The same calculation from the far end gives 2m+2B+o_P(sqrt(m)).

The final left endpoint in either orientation is X+O(1). Both orientations therefore fail, up to an event with probability tending to zero, precisely when both D walks hit 2m and

$$A+B+C\ge0,\qquad -A+B+C\ge0,\qquad A-B+C\ge0.$$

Indeed the first condition blocks the smaller first-row private candidate. The other conditions block the two alternatives to the high candidate. These replacements by limiting inequalities are legitimate even without any independence of the hit events. Each normalized linear combination tends to a continuous normal distribution, so a vanishing-width neighborhood of any of their boundary planes has vanishing probability.

## Separating exact integer hits from the continuous limit

Use the two stopping windows of length h=ceil(log m) in the [elementary density estimate](HILTON-WORDS.md). Given the two stopped histories and every bit outside the windows, the double-hit probability is (2/3+O(2^(−h)))². Failure of a stopping window to exist is exponentially unlikely. At a stopping time Sᵢ is either 2m−h or 2m−h+1, and the next h fair steps therefore determine whether the walk hits 2m.

Replace the left count in the part of each window belonging to any one of the three deterministic segments by half the number of its bits. The resulting sums A₀,B₀,C₀ depend only on the exposed bits and window positions. Each of A,B,C changes by at most 2h. By the same continuity argument, the three displayed inequalities applied to these modified sums differ from the original event with probability o(1). Conditional independence on the windows now shows that the failure probability tends to 4/9 times the probability of the displayed cone under three independent standard normals. This argument also covers windows crossing the boundaries of the three segments.

## Gaussian probability

For independent standard normal variables A,B,C denote the three linear forms above by P,Q,T. Each has variance 3. Their pair correlations are 1/3, 1/3 and −1/3. For any two centered normal variables of unit variance and correlation r, the expected product of the signs is 2 arcsin(r)/π. One proof represents them as projections of a rotationally symmetric planar normal onto two unit vectors making angle arccos(r). Opposite signs occupy angular fraction arccos(r)/π.

By joint sign reversal the single-sign and triple-sign expectations vanish. Expanding the product of (1+sign)/2 for the three coordinates thus gives

$$\Pr(P,Q,T\ge0)=\tfrac18+\tfrac1{4\pi}\left(\arcsin(1/3)+\arcsin(1/3)+\arcsin(-1/3)\right).$$

Multiplying by the double-hit factor gives the stated result. Reversal fixes only 2^{2m} of the 2^{4m} normalized words and hence yields the same limit on unoriented graph isomorphism classes.

[Finite frequency control](density2.py)

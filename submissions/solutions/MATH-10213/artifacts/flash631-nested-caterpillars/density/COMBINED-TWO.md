# Two hooked pairings cover at least 161/162 of the cut-path shapes

A refinement using two layouts for each pairing raises this bound above $23999/24000$. [Refinement and exact quadrature](SIX-NORMALS-TWO.md)

Let Fₙ be the fraction of isomorphism classes of n-triangle cacti whose cut vertices induce a path that have the prescribed Rosa labeling. At n=4m+2,

$$\liminf_{m\to\infty} F_{4m+2}\ \ge\ 161/162.$$

The two constructions are [Hilton in decreasing upper position](HILTON-WORDS.md) and [O'Keefe in decreasing upper position](OKEEFE-TWO.md). For a given graph, try each in both directions. The estimate uses only necessary conditions for all four attempts to fail.

Number the 4m+1 binary moves from zero and fix the middle letter at index 2m to be R. The other 4m letters are independent fair bits. If either neighbor of the middle is R, O'Keefe succeeds outside an exponentially small event. Condition on both neighbors being L, an event of probability 1/4. In that case Hilton retains the normalized letters in either direction while O'Keefe interchanges L and R in both. The fixed number of prescribed bits changes all the following centered counts by at most a constant.

## Three necessary signs

Split the ordered bits into six consecutive intervals of lengths 2m/3+O(1), with the middle boundary at the center. Write Yⱼ for the number of L bits minus half the number of free bits in interval j. For O'Keefe to fail from the left, the walk in its proof must have T_K≤2m at the deterministic K=4m/3+O(1). Reversing the color names gives T_K=K+#L+O(1) in our normalized alphabet; the K letters begin immediately before the middle and run backwards. Their positions occupy intervals 2 and 3 up to a bounded number of boundary bits. Thus Y₂+Y₃≤O(1). The reverse failure gives Y₄+Y₅≤O(1). Hilton failure further requires U≥2m+3 in the forward orientation. Since U equals the total number of L bits up to two bonus units, it follows that ∑Yⱼ≥−O(1). The preceding two requirements imply Y₁+Y₆≥−O(1).

These three necessary signs concern disjoint portions of the word. Under the isolated-center conditioning their probabilities tend independently to 1/2 by the binomial central limit theorem. To combine this estimate with exact local hits below, remove four windows of 2W+O(1) letters from these sums, where W=floor(m^{3/5}). Their centers, measured from the left, are 2m/3, 4m/3, 8m/3, 10m/3, with arbitrary nearest-integer rounding. The removed centered counts in any of the six intervals are O_P(sqrt(W)) and hence o_P(sqrt(m)). More explicitly they have absolute values at most m^{2/5} except with probability tending to zero, by variance bounds. Thus it suffices to impose the three signs on the exterior sums, relaxing each threshold by 30m^{2/5}. These exterior signs still have combined probability 1/8+o(1), and are measurable without reading any window.

## Four distinct integer crossings

There is also one necessary exact hit per attempted construction and direction. As shown in the individual proofs, the Hilton walk runs from its outer end towards the center and must hit 2m at distance 4m/3+O_P(sqrt(m)) from the outer end. The O'Keefe walk runs from the middle towards its outer end and must hit 2m after 4m/3+O_P(sqrt(m)) moves. Thus each walk has its own one of the four disjoint windows above. In that window every step is one or two according to its letter. All exceptional steps are outside the four windows.

Here is a conditional argument for using four factors of 2/3. Expose all exterior bits and the number of L bits in each window. Conditional on this information, the four windows are independent uniform permutations of their respective numbers of left and right bits. The incoming height for each walk is now known, because any other window which precedes it in that walk has been traversed in full, and its total contribution is fixed.

With conditional data of probability tending to one, every window has W+O(W^{3/4}) left letters. For each walk its incoming height has remaining distance (3/2)W+O(m^{11/20}) to 2m. The latter bound follows by the binomial tail estimate at its deterministic entry index, since the entry is W letters before the nominal crossing, its typical prior length is of order m, and any exceptional step contributes only O(1). Both errors are o(W).

Inside a window of length 2W+O(1), all prefix left counts differ from half the prefix length by O(W^{3/4}) with conditional probability 1−o(1), uniformly over the stated typical totals. For instance, the hypergeometric tail bound for a prefix of a word with its total fixed, followed by a union bound over its at most 2W+O(1) prefixes, gives this claim. One can instead divide the usual unconditional binomial tail for excursions about the expected bridge by the probability of the given total, first requiring typical totals within W^{2/3} of W. The denominator is at least exp(−O(W^{1/3}+log W)) by Stirling's formula, whereas a deviation of a sufficiently large multiple of W^{3/4} in a prefix has probability at most exp(−c sqrt(W)).

Put h=ceil(log m). Read a window in its walk's direction until the height first reaches or exceeds 2m−h. Under the stated concentration the stopping time lies between W/2 and 3W/2. The target distance is then h or h−1. With probability 1−o(1), the unexposed remaining population at this stopping history has size at least W/2 and its left proportion differs from 1/2 by O(W^{−1/4}). No assumption on any future prefix is imposed after this stopping history: a bad history consisting of an out-of-range time or imbalanced remainder has total probability o(1) by the preceding bound. Sequentially draw the next h letters without replacement. They can be coupled to h independent fair coins with total error O(hW^{−1/4}+h²/W)=o(1), by comparing the two conditional success probabilities at each draw. Independent increments one and two hit distance d with probability 2/3+(−1/2)^d/3, and the decision takes at most h steps here. It follows that each conditional probability of a hit in its own window is 2/3+o(1), uniformly on typical exterior data and totals. A crossing outside its window has probability o(1).

The four conditional probabilities multiply, since the starting height is fixed and each hit now depends on only one window. Multiply also by the probability of the exterior sign conditions and by that of the isolated center. Including all the discarded events, the failure probability in the original model is at most

$$\tfrac14\cdot\tfrac18\cdot(\tfrac23)^4+o(1)=\tfrac1{162}+o(1).$$

Modulo reversal the same bound holds, since the reversal-fixed compositions form an exponentially small portion. This proof gives a bound on the fraction of shapes with a labeling; it gives no nonlabelability conclusion for shapes missed by the four tests.

[Uniform count on graph shapes](README.md) · [Finite frequency control](density2.py)

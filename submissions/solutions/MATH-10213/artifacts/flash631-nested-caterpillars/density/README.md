# How often Skolem labelings work on a path of cut vertices

Let $F_n$ be the fraction of unlabelled triangular cacti with $n$ triangles whose cut vertices induce a path that admit Rosa's prescribed labeling. There is no bound on a vertex degree. The constructions below give

$$
 1-F_n=O(e^{-cn})
$$

for some absolute $c>0$ over **all** orders. At every $4m$, the complete ordinary construction gives $F_{4m}=1$. [Proof for unrestricted degrees](../all-cut-paths-zero/README.md) At $4m+2$ a run of repeated moves lets the construction move twelve or thirteen triangles at one joint. At $4s-1$, twelve letters of each kind in each quarter suffice and give $1-F_{4s-1}\le8\,2^{-(s-1)}\sum_{j=0}^{11}\binom{s-1}{j}$. [Quarter counts and degree condition](quarter-counts/QUARTERS.md) At $4m+1$ every such shape is covered, so the fraction is exactly one. The earlier estimate for this residue is given below. [Complete order-$4m+1$ theorem](../all-cut-paths-one/README.md) These estimates use the uniform distribution on unlabelled shapes within the cut-path class. [Ordinary relocation](RELOCATED-ORDINARY.md) · [Hooked relocation at $4m+2$](RELOCATED-TWO.md) · [Hooked comparison at $4m+3$](DENSITY-ONE-THREE.md)

Every cut-path shape with maximum degree at most six has a Rosa labeling at every order. For $4m+2$ the proof combines a finite census, exact integer queries and a single-triangle relocation for all $m\ge22$. [Order $4m+2$ and reproduction](degree-six-two/README.md)

At every order $4m$ all cut-path shapes of maximum degree six work. The result at multiples of twelve uses a single-row graft with exact integer bounds. At orders $4m$ with $3\nmid m$, arbitrary joint loads totalling at most $m-20$ also work. [Degree six at multiples of twelve](degree-six/GRAFT.md) · [Individual ordinary graphs](ORDINARY-INDIVIDUAL.md)

At order $4s-1$ the same two pairings cover every distribution of $k$ joint pendants when $3k<4s-34$, and every cut-path shape of maximum degree six, at every such order. [Finite degree-six check](degree-six/README.md) [Deterministic bounds](LINEAR-AND-DEGREE.md)

The fraction can also be bounded when the entire multiset of cut-vertex degrees is prescribed. The bound depends on the largest run length and on how many runs have length at least two. Near a common run length, every permutation is covered at sufficiently large orders. [Prescribed-degree bounds](prescribed-degrees/README.md)

## The underlying counting measure

Read the cut vertices in path order and write their degrees as $2(1+\ell_i)$. Every composition of $n-1$ into positive parts $\ell_i$ occurs. Join consecutive vertices by one triangle and complete their prescribed incidences with bare triangles. A joint with two adjacent cut vertices receives $\ell_i-1$ bare triangles, an end joint receives $\ell_i$, and a sole joint receives $1+\ell_i$. No triangle contains three cut vertices because these would induce a cycle. These facts also show that two of these cacti are isomorphic exactly when their compositions agree up to reversal.

A word of $n-1$ fair independent left or right moves gives a uniform composition by taking its successive run lengths. Complementing all letters gives the same composition. The $n-2$ break indicators between letters give the total number of shapes

$$
 T_n=(2^{n-2}+2^{\lceil(n-2)/2\rceil})/2,\quad n\ge2.
$$

The second summand before division counts reversal-fixed compositions. If a fraction $p_n$ of all oriented words yield labelings, the labelled fraction among unlabelled shapes is at least $p_n/(1+2^{-\lfloor(n-2)/2\rfloor})$. A labeling for either orientation suffices. The word proofs build the labels and recover exactly the specified runs. Fixing the name of the letter at a particular position leaves all other letters independent and fair.

## Ordinary orders one modulo four

Use the [reversed Bang construction](../prescribed/ONE.md), now allowing runs of any length. Its deterministic endpoint and private-label separations through the last part use only monotonicity and the listed gaps, apart from the upper bound on an early right private label. It suffices to check that label against the final right endpoint. Put $u=L_C$ at the middle exception and let $a=u-L_i$ on an early row. Normalize the large move to the left. A required early right placement has $i\le m+1$ and value at most $u+9m+5-3a/2$, as in the referenced proof.

Let $A$ count the left moves in the final $m-1$ moves before the large move. Then $a\ge A$ whenever a right placement is required. Let $b$ count the right moves in the $2m-1$ moves after the large move. The last right endpoint is $u+10m+2-b$. For $m\ge22$, $A\ge(m-1)/3$ and $b\le4m/3$ give strict separation, since the available margin is at least $m/6-7/2>0$. These counts have the binomial distributions with $m-1$ and $2m-1$ trials and success probability one half. The usual fair-coin exponential tail estimate bounds the failure probability by $e^{-(m-1)/18}+e^{-m/9}$. Reversal-fixed shapes have exponentially small weight, giving the first claim.

### A deterministic guarantee for arbitrarily distributed pendants

Start with a pure snake, select any multiset of its joints and attach one additional triangle at each occurrence. Thus a joint may receive many additional triangles. If the final order is $4m+1$ and the number $k$ of added triangles satisfies $3k<4m-20$, **every such shape is graceful**. For instance, at order 401 any distribution of up to 126 added triangles works. The 401 triangles include the added triangles. For a given cut-path shape the precise value is $k=\sum(\ell_i-1)$, the number of equal adjacent letter pairs in its move word.

Normalize the middle large move to L as above. Let $P,Q$ be the numbers of adjacent RR pairs lying entirely before and entirely after this move. A segment of $N$ letters with $e$ adjacent RR pairs has at most $(N+1+e)/2$ right letters: compress each right run to one letter and count the separating left letters. For a required early right placement $i\le m+1-a/2$ as above. The $2m-i$ moves between that row and C therefore give
$$
 2a\ge 2m-i-P-1\ge m-2+a/2-P .
$$
The early high private is at most $u+9m+5-3a/2\le u+8m+7+P$. Since $b\le m+Q/2$, the least right endpoint is at least $u+9m+2-Q/2$. Failure in this orientation therefore requires $P+Q/2\ge m-5$.

The two middle letters of this even-length word exchange roles on reversal. If they are equal, both normalize to L, and the reverse orientation has counts $Q,P$. Indeed the middle letters moved between the two counting segments are L and contribute no RR pair. Failure both ways would give $3(P+Q)\ge4(m-5)$, but $P+Q\le k$. If the middle letters differ, the reversed normalization interchanges L and R. Failure in both orientations would require at least $m-5$ repetitions of each of the original letters, hence $k\ge2m-10$. This also shows that $k<2m-10$ suffices whenever the middle letters differ. All other label separations in the construction apply regardless of the run lengths.

## Ordinary orders divisible by four

Use the order $4m$ pairing in Table 12 of Alkasasbeh, Dyer and Howell. In descending width, the early regular rows have zero-based index $i$, width $12m-d$ and gap $4m-3-2i$. For $0\le i\le m-2$ take $d=i$, and for $m\le i\le2m-3$ take $d=i+1$. Between them is the unit row of width $11m+1$. The next two rows C and B have (width, gap) equal to $(10m+1,2m-1)$ and $(10m,4m-1)$. The final $2m$ rows have widths $8m+1-j$ and gaps $4m-2j$, starting at $j=0$. [Published pairing, Appendix A](https://combinatorialpress.com/ars-articles/volume-159/graceful-labellings-of-variable-windmills-using-skolem-type-sequences/)

The middle letter of the word gives the move just after B. Normalize this letter to L and put $u=L_B$. The next left endpoint is $u+2m-1$. Select $L+g$ on an early regular row when $L+g\le u+2m-3$, and $R-g$ otherwise. Put the unit private label in the one-position hole at the next step of size two. Choose $R-g=u+6m+1$ at B and $L+g$ throughout the final rows. If the move from C to B goes left, C uses $u+2m-2$. If it goes right, C uses $u+8m+2$.

The early left candidates strictly decrease and the right ones strictly increase, including across the unit row since the regular gap there drops four as widths change by three. The smallest possible early left value exceeds $u$ since its gap is three and at most two unit steps remain to B. The final private labels decrease from $u+6m-1$ to two above the final left endpoint. Every early right private is at least $8m+3$, above B's private since $u\le2m$. These statements separate all labels except a possible early right placement at a high endpoint, or the right choice of C at an early right private or a high endpoint.

An early right choice satisfies $g\ge a+2m-2$ where $a=u-L_i$, hence $i\le m-(a+1)/2$. Its selected value is at most $u+8m+3+i-a\le u+9m+5/2-3a/2$. The right endpoint at the end is $u+10m-b$, where $b$ counts right moves after the large move. For every such $i$, $a$ is at least the number of left moves in the last $m-1$ moves before B. With probability $1-O(e^{-cm})$ this is at least $(m-1)/3$ and $b\le4m/3$. For all sufficiently large $m$ this leaves all early right choices and $u+8m+2$ strictly below the least right endpoint. The same high-probability bound holds simultaneously in both orientations by the union bound. The unit hole is separate from the selected privates by these same inequalities.

If a neighbor of the central letter agrees with it, orient the word so that C goes left to B. This handles three quarters of the words, apart from the exponentially rare count deviations. For the remaining quarter both neighbors of the normalized center are R. Conditional on these three fixed bits, the two halves outside the center are independent. In a given orientation the possible collision with C is determined solely by the half before the center.

For $i<m-1$, the early right candidate is $8m+3+i+L_i$. Equality with C requires $i+L_i=u-1$, and the early row actually takes that value only if $3i\le2m-2$. For $i\ge m$ the right candidate is $8m+2+i+L_i$, and equality would require $i=u-L_i\le2m-1-i$, which is impossible. Write $k=2m-1-i$. Read the moves immediately before the center backwards. Define $X_k$ to be $k$ plus the count of left moves in those $k$ positions, with one extra if the width-two move is included and goes left. The first move is the fixed R. A collision thus requires the increasing walk $X_k$ to hit $2m$ at or after

$$
 K=2m-1-\lfloor(2m-2)/3\rfloor.
$$

At time $K$ the double step has already occurred. The remaining increments independently take values one and two with equal probabilities. The chance that their walk ever hits $h\ge0$ is $2/3+(-1/2)^h/3$, by the recurrence with boundary values at zero and one. The mean of $X_K$ differs from $2m$ by a bounded amount. Apart from a bounded perturbation $X_K$ is $K$ plus a binomial count with $K-1$ fair trials. The central limit theorem gives $\Pr(X_K\le2m)\to1/2$ and $\Pr(|X_K-2m|\le m^{1/4})\to0$. The probability of the one-sided collision is therefore at most $1/3+o(1)$. This bound allows the remaining walk to run forever and so also bounds its finite chance. Both sides have to fail for an unlabelled graph to be missed. Independence conditional on an isolated center bounds that probability by $(1/4)(1/3+o(1))^2+O(e^{-cm})$.

## An additional Hilton lower bound at order 4m+3

Use Hilton's order $4m+3$ pairing in [Table 15 of the same paper](https://combinatorialpress.com/ars-articles/volume-159/graceful-labellings-of-variable-windmills-using-skolem-type-sequences/). The published pairs give the rows listed in the checker. Normalize the first move to R, skipping the forbidden label $12m+9$. After the first move, let the next $2m-2$ unit moves be unrestricted. Require the three moves following them to be R, L, L, with respective widths lost of two, $m$, and $m+2$. The last $2m$ moves are unrestricted except for the count inequality below.

Let $u$ be the number of initial unit moves to the left, $S_j=2L_j-j$ after $j$ unit moves, $M=\max_{0\le j\le2m-2}S_j$, and $D=M-S_{2m-2}$. Let $b$ count the final right moves. The construction works whenever

$$
 u\le m-1,\qquad b\le m-3-D.
$$

The top private label is $2m+1$. On regular early rows take $L+g$ when it is at most $u+m-1$ and $R-g$ otherwise. The low choices decrease strictly to a value at least $u+3$. At the large exception choose $u+6m+5$. At the unit exception choose $u+m+1$, the first label skipped in the second large jump. The first late left endpoint is $u+2m+2$. The first late private is $u+6m+4$, and the succeeding $L+g$ privates decrease to two above the last left endpoint. The top private lies strictly between $u+m+1$ and $u+2m+2$. All early high choices are at least $8m+7$. They are at most $11m+8+M-u$ because $L+R=12m+8+S_j$ and a high choice has $L+g\ge u+m$. The smallest right endpoint is $u+10m+8-b$, strictly above these choices under the displayed hypothesis. Thus every row supplies exactly its three prescribed differences with the required graph incidences and omitted hook.

There is a positive limiting fraction of eligible words. Reverse and negate the initial simple walk. Its maximum is $D$, and its terminal displacement is nonnegative exactly when $u\le m-1$. For any fixed $a>0$ the fraction of such walks with maximum at most $a\sqrt{2m-2}$ tends to

$$
 2\Phi(a)-\Phi(2a)-1/2.
$$

Here $\Phi$ is the standard normal distribution function. Indeed the reflection principle subtracts the endpoint probabilities reflected across the first forbidden level from those ending between zero and that level. The ordinary binomial central limit theorem gives the displayed difference; rounding an endpoint changes its limiting probability by zero. The independent binomial $b$ has variance $m/2$. The probability that $b\le m-3-a\sqrt{2m-2}$ tends to $\Phi(-2a)$. The factor for the three prescribed central moves is $1/8$. At $a=1/2$, the lower bound on $\liminf F_{4m+3}$ exceeds $0.00082$. This conservative number is a guaranteed fraction of graphs.

One can keep the entire distribution of $D$. Its joint distribution with a nonnegative terminal displacement has the continuous limiting subdistribution just computed. Conditioning on $D/\sqrt{2m-2}=a$, the binomial tail converges to $\Phi(-2a)$, uniformly on bounded intervals by the binomial central limit theorem. The omitted tail beyond any fixed $a$ is bounded by the binomial tail at that $a$; it vanishes as $a$ tends to infinity. Thus the limiting fraction satisfying this one-direction rule is

$$
 \frac18\int_0^\infty [2\phi(a)-2\phi(2a)]\Phi(-2a)\,da
 =\frac{3}{64}-\frac{\arctan 2}{8\pi}
 =0.00282295\ldots ,
$$

where $\phi$ is the standard normal density. To evaluate the integral use independent standard normals; the event that one coordinate is positive and the other is below a negative multiple of the first occupies planar angular fraction $1/4-\arctan(t)/(2\pi)$ for multiplier $t$. The exact constant is another lower bound on $\liminf F_{4m+3}$.

The checker also uses the exact reflection count at each endpoint and possible $D$, together with the finite binomial tail for $b$. A direct enumeration of all normalized words at $m=3,4$ checks that calculation against the constructed graphs.

[Finite reflection and word-count checks](path_density.py) · [Submission replay record](../verification.json)

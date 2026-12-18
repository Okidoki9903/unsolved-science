# Rosa labelings with four cut vertices and independently prescribed fan sizes

A triangular cactus is a connected graph whose blocks are triangles. Its order is the number of triangles. A bare triangle attached to a hub has two new vertices. Write ε=0 if the order n is 0 or 1 modulo 4, and ε=1 otherwise. A Rosa labeling here means an injection into [0,3n+ε] for which the edge differences are [1,3n−1] together with 3n+ε.

**Uniform four-cut conclusion.** Every four-cut triangular cactus of order at least 938 has a Rosa labeling, for arbitrary nonnegative extras. The proof uses the two front constructions below and absorbs a small fourth load into the core. [All-profile proof and verifier](ALL_PROFILES.md)

**Four independent loads.** Take any triangular cactus with exactly four cut vertices. Delete bare triangles while keeping all four vertices cut, obtaining its minimal core. If the original cactus had at least 53 extra bare triangles at **each** cut vertex above this minimum, it admits a Rosa labeling. All four extras may be prescribed independently. The more general sufficient conditions in the proof can also be used when individual loads are smaller.

**Three independent loads.** For any of the same minimal cores, add bare triangles at any three of its four cut vertices in arbitrary numbers, keeping the fourth at its minimum. Every resulting order n≥293 admits a Rosa labeling. Certain cores and residues qualify at smaller orders. This result leaves finite orders below the individual cutoffs, where separate earlier work covers all configurations with at most two nonzero extra loads.

These are partial results on the conjecture for every triangular cactus. The seed, front and rounding choices below do not establish that 53 or 293 is necessary.

## Common affine construction

After temporarily dropping bare triangles, the block incidence tree of the four cuts gives exactly three core shapes. If h_i blocks contain i cut vertices, counting edges gives h₂+2h₃=3. Three two-cut blocks give a path or a star. One three-cut block and one two-cut block give a triangle of cut vertices with a link at one of them. Restore a single bare block at each cut that would otherwise be on only one block. The three minimal core orders e are 5, 6, 5 respectively. The [earlier two-mark analysis](../four-cut/README.md) includes the incidence-tree derivation.

At a symbolic height T a negative code −p means vertex label T+p, while a nonnegative code is its literal label. Each entry in the tables gives a seed of order R consisting of the named core plus R−e bare triangles at a named root of label zero. Its constant edge differences are [1,R]. The remaining differences are T+[1,2R−1] and T+2R+ε. The marked high offsets exceed every low seed label. All high offsets are positive and at most 2R+ε. These assertions concern both fixed core incidences and extra triangles. The [seed checker](check.py) reads the literal signed labels, checks every edge as a constant or as an affine expression, checks the four hub multiplicities and counts the distinct vertices. In particular, two different high marks may share a triangle; no proper coloring of the seed has been assumed. An all-high triangle would contribute three constant differences. Every triangle already requires at least one, so a seed of this type cannot place all three vertices of a triangle high.

Choose positive integers r,s with n=3r+1+2s and s divisible by four. Write m=n−R, T=n+2m, F=2r+1, B=F+s, K=r+s−R. There are F simple rows
~~~
(x, n+1−x)        for 1 ≤ x ≤ r,
(x, 5r+3+2s−x)    for r < x ≤ 2r+1.
~~~
The second coordinates form [F+1+2s,2B], in two consecutive blocks. The gaps exhaust [r+2s+1,n] by opposite parities. Fill the hole [F+1,F+2s] with an ordinary Langford pairing of order s, defect R+1, and the suffix [2B+1,2m] with an ordinary Langford pairing of order K, defect R+s+1. Their gap intervals are [R+1,R+s] and [R+s+1,r+2s]. The three sets of rows partition [1,2m]. Initially every row (x,y) gives triangle (0,n+x,n+y). The resulting differences are the missing intervals [R+1,n] and [n+1,T].

An ordinary Langford pairing of order h and defect d exists for h≥2d−1 when h is 0 or 1 modulo four for odd d, and 0 or 3 modulo four for even d. Our parameter checks include s≥2R+1 and r≥3R+s+1. For each row of either table, R and n have the same Rosa type. Since s is a multiple of four and r≡3(n−1) modulo four, K≡3(n−1)−R modulo four. For an even R this gives 0 or 1, and for an odd R it gives 0 or 3. Thus both ordinary pairings exist, including for the near-graceful cases. [Simpson, *Langford sequences: perfect and hooked*](https://doi.org/10.1016/0012-365X(83)90008-0)

## Four active hubs

Use three high marks with ordered offsets U₁<U₂<U₃ of the same parity. Put δ=U₃−U₁. The [table](ordered-four.json) supplies such seeds for all orientations except the root at the end outside the central triangle of the mixed core. Exactly in that placement all three marks would be high on one triangle. The table has 50 canonical typed offset orders, covering 132 named ones.

Let A be the root's prescribed extra and Aᵢ the extra at the mark with offset Uᵢ. All B front triangles will move to high marks. Let
~~~
f = K−(A−R+e) = (n+s−1)/3−e−A.
~~~
The suffix gives f petals to U₁ and the remainder to the root. Give every hole triangle to U₃. The numbers of simple rows to assign to U₁,U₂,U₃ are A₁−f, A₂, A₃−s, summing to F. The following sufficient conditions concern the actual loads:
~~~
A≥R−e,  2δ≤f≤A₁,  A₃≥s,
2s>δ,  r≥2δ,  r+2s+1>U₃,  n>2R+1,
and the two Langford conditions above.
~~~
Then the counts are nonnegative and f≤K. The proof below bounds the number of required suffix moves for these quotas.

In decreasing order of the simple end y, assign these three exact counts in nondecreasing order of U. Reflecting a row to the mark T+U gives the two other labels 2m+U−x, 2m+U−y. Simple end values U−y strictly increase in this ordering. They lie below the hole values U₃−z since z<y and U≤U₃. A simple start and simple end cannot collide because their positions differ by more than δ. All hole values are distinct. Starts in distinct simple families cannot collide: smaller starts (family one) are assigned at least the offset of larger starts (family two).

Within either family, x increases by one and U is nondecreasing. If there are h rows and offset variation v, the walk U−x decreases by at most one at each step and its net decrease is h−1−v. It attains at least h−v distinct values. Even if this last lower bound is negative the number of repeated values, counted with multiplicity beyond the first, is at most v. The variations in the two families sum to at most δ since they occupy consecutive pieces of one nondecreasing list. Select all redundant simple starts except one representative of each value. Also select every start x≤δ and every start with U−x=U₃−z for some hole position z. Such hole conflicts have F+1−δ≤x≤F, hence there are at most δ.

In each selected row put j=y−x and replace its start label 2m+U−x by T+U−j. The triangle still realizes j,n+x,n+y. Its new label lies below T because j≥r+2s+1>U₃, and above every low seed label since j≤n and U exceeds every low seed label. Within each family the values U−j strictly increase as x increases. Across the two families the gaps have opposite parity and all U have the same parity. A new label could meet an ordinary reflected label only at a slot q=j−n+U'−U≤δ, whose original start value has been removed. All other reflected outer labels lie above the seed lows and below T.

A new label can meet a stationary suffix label n+q only if q=2m+U−j. When x≤δ, its simple end is in family one and j=n+1−2x. Thus q≤n+2δ because U≤2R+1. The suffix starts at 2B+1=n+r+2>n+2δ. Removing these first starts has zero suffix cost. The possible obligations from all the remaining repaired rows number at most δ from duplicate starts plus δ from hole conflicts. Reflect to U₁ the owner of every such suffix position, then any further owners until exactly f move. A reflected suffix label cannot collide with a normal reflected front label: its position is higher and its offset is no larger. A stationary suffix label cannot collide with any normal reflected front or suffix label because the required position sum would be n−2R+U≤n+1, whereas a single suffix position exceeds n+1. Both the stationary and reflected suffix groups separately preserve injectivity. This proves the construction under the displayed conditions.

To verify the uniform form, call the least load m₀. Choose one of the two smallest loads for A and the largest for A₁. The other two may take either offset order. Write w for the largest. Since at least three loads are at least A and the remaining one is at least m₀, 3A+m₀≤n−e. Also n−e≤A+3w and A≥m₀, hence A+w≥(n−e+2m₀)/3. Consequently
~~~
f ≥ (s+m₀−1−2e)/3,       f ≤ w if s≤m₀.
~~~
For every ordering of four labeled loads and every residue of n modulo 12, the [arithmetic checker](four_check.py) finds a permitted root, a seed and s≤53 such that
~~~
s≥2R+1,  2s>δ,  s+53−1−2e≥6δ,
4·53+e ≥ max(9R+5s+4, 6δ+1+2s),      n≡1+2s (mod 3).
~~~
These imply all the displayed hypotheses for any m₀≥53, since n≥4m₀+e and U₃≤2R+1. The search verifies 864 named order/residue cases by integer arithmetic. Ties may be resolved in either order.

## Three active hubs

Order the extras a≥b≥c at marks o,v,w. The fourth extra is zero. Use the [three-mark table](front-seeds.json). It covers all 28 ordered triples of active hubs up to core automorphisms, for each n modulo 12. There are two high offsets U,V at v,w. Put t=2R+1−U and Δ=max(0,V−U). The completed configuration moves b front rows to U and c suffix rows to V when b≥2. The remaining rows stay at zero.

A moved and a stationary row can collide only at two slots summing to n+1−t. Join the front owners of every such pair; a union of connected components may move together. If t>0, the end n+1−x at a first-family start x meets x−t whenever positive. The first r starts form t chains on residues modulo t. The hole slots have distinct complements [r−t+1,r+2s−t], meeting each chain end once. If j hole owners link two chain ends, t−2j meet one end and one further row, and s−t+j link two further rows each. The last kind give size-three components. The remaining r−2s+t+1 starts pair to one another, giving twos and at most one singleton. The front assumptions are s≥2t+6 and r≥2s+4. The components which avoid the chains have total L=r+s−2t+1+3j≥r+7, including at least two twos and a three. These small components attain 0,[2,L−2],L. Indeed 2,2,3 give this property initially, and adding any g in [2,L−3] preserves it by the overlap of the two shifted intervals. A singleton if present fills the omitted values. Any chain component has size at most r+2 and at least two, so the same induction attains at least 0,[2,B−2],B on the whole front. For example, the complement of the first hole slot is r+2s−t and that of the last hole slot is r−t+1. The high ends of the second family exceed n and therefore have no positive complement when t≥1.

When t=0 (possible at the hooked top offset U=2R+1), each of the first r ends complements its own start. These rows are isolated. Each hole pair links two distinct later starts and gives a size-three component. The remaining r−2s+1 starts form twos with at most one singleton. The r initial singletons, followed by twos and threes, attain every total. This explains the 12 top-offset rows of the table.

If b≥2 choose b front rows as above. Two moved front/suffix rows could collide only when the suffix position minus the front position is V−U. Exclude the owners of the first Δ suffix slots; choose any c from the rest. A stationary/reflected pair with a suffix position would need a sum at most n+1. The suffix starts above n+1. If b=1, then c≤1. Use a single suffix row at U and avoid its owner and the at most two marks on the suffix translated by V−U when picking a row at V. If b=0 all rows stay at zero. Stationary and reflected labels avoid the seed as in the four-mark proof.

For each stored first order in a residue class, the checker verifies r≥2s+4, the Langford inequalities, b≤floor((n−e)/2)≤B−2, c≤floor((n−e)/3)≤K−Δ, K≥4 and a≥ceil((n−e)/3)≥R−e. On increasing n by 12, r, K and floor((n−e)/3) increase by four, B increases by eight and floor((n−e)/2) by six. Every condition therefore persists. The largest first valid order minus twelve is 292, giving the uniform cutoff n≥293.

## Replay and limits

Run with the Python standard library from this directory.
~~~
python -I -O -B check.py
python -I -O -B four_check.py
python -I -O -B four_literal.py
~~~
The first command checked 336 three-mark seed/residue certificates and rebuilt the complete labelled graphs in 224 examples. The second checked the four-mark seed orders and all 864 load-order/residue decisions. The third rebuilt all vertex labels, hub multiplicities and edge differences for 800 four-mark examples across ordinary and hooked orders 269 through 2637, including the boundary f=2δ. The mathematical extension to arbitrary orders uses Simpson's ordinary Langford theorem.

The uniform all-profile extension also covers every order at least 938. Some smaller four-cut cases with three or four positive extras remain outside these results. [All-profile theorem](ALL_PROFILES.md)

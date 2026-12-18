# A uniform order bound for all four-cut triangular cacti

**Theorem.** Every triangular cactus with exactly four cut vertices and at least 938 triangles has the labeling predicted by Rosa. All four fan sizes are arbitrary. For smaller orders the previous results still apply. This cutoff is sufficient and may be further reduced.

Use the three minimal cores, the definition of a Rosa labeling and the two Langford fronts of [RESULT.md](README.md). That document and the cited ordinary Langford theorem are prerequisites. This proof uses only the two existing finite seed tables plus [small-absorptions.json](small-absorptions.json). The latter contains signed-row instructions rather than assumptions about SAT.

Let e denote minimal core order. Sort the four numbers of extra petals as a≥b≥c≥d. Once d≥53 the four-hub result applies at any compatible order. It remains to handle d=0,…,52. The largest hub o will be the root when we absorb d. Let i,j be the hubs with loads b,c, respectively, and let w have load d. Ties may be broken in any order.

A type-compatible seed of order R provides root 0 and high marks T+U,T+V at i,j, both offsets above every old low. The seed already has R−e extras at the root. The marked w is either an old low W>0 or an old high T+W. For each new prefix, take an ordinary Langford pairing of p pairs and defect R+1; its positions are [1,2p], its gaps [R+1,R+p]. Increase every old high offset by 2p, leaving all lows unchanged. Without any relocations the added triangles are (0,T+x,T+y) on the prefix pairs. They supply the new constant gaps and the high differences T+[1,2p]. Taken together with the old seed these are exactly the two seed bands of order R'=R+p. The old top offset moves to 2R'+ε. The admissible congruences of an ordinary L(p,R+1) ensure R' has the same Rosa type as R: p is 0 or 1 modulo four for R even, and 0 or 3 for R odd. The two prospective high anchors have offsets U'=2p+U and V'=2p+V.

* **High w.** Let L be the greatest old low. Exclude owners of the first max(0,W−min(U,V)) positions and the last max(0,L−W+1) positions. Choose p large enough that at least d owners remain. Reflect d such rows to the shifted w. Each new low has the form 2p+W−q and lies strictly between L and min(U',V'). All new lows are distinct. The stationary highs occupy prefix slots below the shifted old highs. The enlarged seed has all d required petals at w, and its other new petals at o.
* **Low w.** Write D=max(0,U−V). Choose an admissible p with p≥d+W, p≥R+W+D, d≥D and p≤2d. The owners of the first D and last W positions are disjoint. Otherwise a pair would have gap at least (2p−W+1)−D>p+R, exceeding the largest Langford gap. Put exactly g=p−d rows at the shifted high i, including every owner of the last W positions and excluding every owner of the first D. This is possible because g≥W and g≤p−D. Reflecting these rows gives distinct new lows 2p+U−q. They exceed every old low and are below both U' and V'. Translate all d other rows by W to the low mark w. Their two outside labels are T+q+W in the prefix band T+[1,2p], since none of these rows owns a last-W slot. They are pairwise distinct and below every old shifted high. The reflected and translated labels lie in separate bands. Thus the new seed has exactly d petals at w, g≤d≤b petals at i, and all its original root extras.
* **Small explicit prefixes.** Each instruction pairs the order-p extremal Langford list of defect R+1, p=2R+1, with a word. Its six possible triangle triples, writing −z for the high label T+z, are
  ~~~
  (0,−x,−y), (0,y−x,−y),
  (W,−W−x,−W−y), (W,W+y−x,−W−y),
  (−U',U'−x,U'−y), (−U',−U'+y−x,U'−y).
  ~~~
  The checker directly verifies that each selected triple contributes constant y−x and high offsets x,y, introduces two new distinct vertices disjoint from the shifted seed, and stays in the required low and high bands. It counts exactly d new triangles at w and no more than d at i. The rest are at o. The stored extremal list is (x,3D₀−x) for x=1,…,D₀ and (x,5D₀−1−x) for x=D₀+1,…,2D₀−1, with D₀=R+1. Comparing the two consecutive end intervals and opposite gap parities proves the required Langford property.

For d=0 use the original seed unchanged. In each absorption let g be the number of newly prescribed petals at i and E=e+d+g. Above the enlarged core, the remaining demand at o,i,j is a,b−g,c, and the existing root payment is R'−E. The root has the greatest demand, while either of the other two can come second after subtracting g. Their maximum is at most floor((n−E)/2) and their minimum at most floor((n−E)/3), since a≥b−g,c. The conservative order test n≥4R'+E guarantees the root can pay the already assigned extras. For every target residue choose a multiple of four s with n≡1+2s modulo three and
~~~
s ≥ max(2R'+1, 2(2R'+1−min(U',V'))+6,
        3R'+3|U'−V'|−E+1).
~~~
Write r=(n−1−2s)/3. The remaining conditions are r≥2s+4 and r≥3R'+s+1. They are precisely the three-hub front hypotheses, using E in the capacity inequality for the smaller load. Either high mark can receive the front, so the inequality uses the absolute offset difference. For clarity, B=2r+s+1 satisfies B−2−(n−E)/2=(r+E−3)/2≥0, and K=r+s−R' satisfies K−(n−E)/3=(s+E−1)/3−R'≥|U'−V'|. Reflection gives the exact four original totals.

Alternatively apply the four-hub front without absorption for this specific named order and value d, if its inequalities hold. For the direct test the root is one of the two smallest and the lowest offset receives the largest load. As in [RESULT.md](README.md), it suffices to find a multiple of four s≤d with s≥2R+1, 2s>δ, s+d−1−2e≥6δ, n≡1+2s modulo three, and n≥max(9R+5s+4,6δ+1+2s). This test improves the cutoff for many small d. All tests are preserved when n grows by twelve in its residue class.

[absorb.py](absorb.py) enumerates the 28 ordered named mark triples up to automorphisms, 53 fixed smallest loads and twelve target order residues, for 17,808 decisions. It takes the least valid starting order among the proved constructions for each decision. The largest of these first orders is 949 in residue one modulo twelve, so the largest potentially uncovered order is 937. The maximum selected enlarged or original seed has 44 triangles. Of the decisions, 9,886 use the direct four-hub front, 4,660 high-w absorption, 2,640 low-w absorption, 336 the unmodified seed and 286 an explicit prefix. The 286 decisions use 49 distinct explicit words.

~~~
python -I -O -B absorb.py
~~~

[absorb_replay.py](absorb_replay.py) independently constructs the enlarged affine seed, completes its remaining three fans and checks the entire graph's vertex range, four named loads and edge spectrum. The replay passed on 12 low-mark translations, 12 high-mark reflections and all 71 literal helper words, at orders 808 through 4189.

~~~
python -I -O -B absorb_replay.py
~~~

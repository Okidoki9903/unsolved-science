# The sixteenth Dedekind number is 4 modulo 8

**D(16) ≡ 4 (mod 8).** In particular its 2-adic valuation is exactly two. Here D(n) counts all monotone Boolean functions on n labelled bits, including both constants. This improves the [earlier project calculation](../extensions/README.md) of 0 modulo four. The integer D(16) itself remains undetermined by this calculation.

The main observation is a sharp lower bound on the size of a binary tree orbit preserved by duality. It saves an entire level of subgroup enumeration. The calculation uses eleven fixed counts, six in stage A and five in stage B. The largest quotient contains 252 points.

## A bound on orbits preserved by duality

For a finite poset P with an order reversing involution d, let c(I) be the complement of d(I) for a lower ideal I. The involution c commutes with every order automorphism commuting with d. A move g sending some p to d(p) can never send I to c(I). In fact membership of d(p) in gI equals membership of p in I, whereas membership in c(I) has the opposite truth value.

**Lemma.** For h ≥ 1 let W(h) be the automorphism group of a complete rooted binary tree with 2^h leaves. For any action of W(h) on a set X and any orbit of size less than 2^h, any two members of that orbit can be joined by a tree automorphism with no fixed leaf.

At h = 1 the orbit is a singleton and the leaf exchange works. For the induction, write H for the product of the two child groups, and s for the root swap. The full orbit of x is Hx ∪ H(sx). Every destination in H(sx) can be reached with the root swapped and hence with no fixed leaf. If the destination is outside H(sx), those two H-orbits are disjoint and equally large, since s normalizes H. Thus |Hx| is less than 2^(h−1). Reach the destination by a left move followed by a right move. Each child orbit used along this path is contained in Hx. Apply the induction hypothesis to each step, replacing its move by one fixing no leaf in its half. Their product works.

On the Boolean lattice B(2^h), take d to complement all bits. A permutation fixing no leaf in this 2-group has cycles of even length, so alternating bits around each cycle gives p with gp = d(p). It follows that **any orbit of ideals taken to itself by c has size at least 2^h**. The ideals defined by requiring one specified bit to vanish are self-dual and form a single orbit of size 2^h, attaining the bound. The same argument for the lower bound applies even to arbitrary families of bit strings.

**Corollary for other dimensions.** For h ≥ 1 and n ≥ 1, if 2^h divides n, use independent W(h) actions on blocks of 2^h coordinates. In an orbit of size less than 2^h, each step in a sequence of block moves has a block orbit contained in that full orbit. Replace each move by one fixing no leaf of its block, even if the original move is the identity. Their product maps some word to its complement. The same lower bound on the size of an orbit stable under c follows, again attained by a coordinate projection. In particular for every positive n divisible by eight, the formula below with only index-two kernels works with this product group. For this product group, use a separate character for each block. The resulting counts can still be large.

A variant will also be useful. Start at height one with a six-point poset T of rank sizes 1,1,2,1,1, all points of different ranks comparable. The action exchanges the two middle points, called twins. Reversal fixes the twins and interchanges opposite ranks. Use the identity as the chosen move on a singleton orbit at height one. It maps a twin to its reverse. At each higher level form the product of two copies with an optional half-swap. A move using the half-swap sends the tuple of minima on one side and maxima on the other to its reverse. Without the half-swap, concatenate the two witnesses supplied recursively. Thus on T raised to the product power 2^(h−1), any orbit of ideals preserved by c again has size at least 2^h. Both proofs give witnesses in the middle rank.

## Why only index-two kernels enter

Suppose h ≥ 3. Orders of the groups and their orbit sizes are powers of two. Orbits of size four occur in distinct pairs under c. Larger orbits are individually divisible by eight. This remains true when counting any union of orbits closed under c. Write F(K) for the number of ideals fixed by subgroup K. Orbits of size two have a unique index-two stabilizer K and contribute precisely F(K) − F(G) for that K after the fully fixed ideals are removed.

For a normal subgroup N, the ideals not fixed by N form such a stable union, and no fully fixed ideal occurs there. Consequently the total number of ideals is congruent modulo eight to

    F(N) + Σ [F(K) − F(G)],

where the sum runs over index-two K that do not contain N. Taking N = G gives the ordinary version with all index-two kernels.

Every index-two subgroup is the kernel of a nonzero character to the additive group of two elements. Within one tree, an elementary exchange at a node is conjugate to all exchanges at its level. Thus a character assigns a single bit to each level. Conversely the parity of the swaps at each level is a homomorphism, since composition just permutes the nodes whose bits are added. These parity maps realize every assignment. Encode the character as an integer with the bottom level in its least significant bit.

## Two applications in dimension sixteen

**A.** The zero sets of monotone functions are the lower ideals in B(16). Use the tree of height four and take N to consist of independent tree automorphisms inside each of the four consecutive four-bit blocks. This is a normal subgroup, and its quotient on a block first replaces each pair by its weight, then sorts the two weights. The result consists of pairs 0 ≤ i ≤ j ≤ 2, ordered coordinatewise. This is exactly T above, with reversal (i,j) ↦ (2−j,2−i). Independent actions give a product, so F(N) counts ideals of T⁴.

The characters to sum have either of their bottom two bits set. If the bottom bit and some higher bit are set, the kernel has the same point orbits as the whole group. Indeed a word with an equal adjacent pair is fixed by the exchange there. Otherwise sort every pair to 01, after which the exchange at the selected higher level fixes the result. Conjugating back gives a stabilizer element of character one in either case. Any move can then be adjusted to have character zero without changing the destination of this word. Only 1, 2, 6, 10 and 14 remain.

**B.** Use the height-three action on T⁴ from the variant, now with all index-two kernels. If both the bottom bit and a higher bit are set, a word with a non-twin coordinate has a fixing twin exchange. Otherwise move all coordinates to the same twin and use a higher exchange as before. Only 1, 2, 4 and 6 remain.

An ideal fixed by K is exactly an ideal of the quotient order on point orbits, pulled back to the original poset. A comparison is witnessed by comparable representatives. Any chain of such comparisons can be aligned by the group action. Here the actions preserve rank, so there are no cycles of strict comparisons.

| Stage and character | Quotient points | Ideals | Modulo eight |
|---|---:|---:|---:|
| A, full group | 231 | 2,936,938,014,488 | 0 |
| A, 1 | 232 | 5,272,533,680,512 | 0 |
| A, 2 | 252 | 72,204,917,901,576 | 0 |
| A, 6 | 237 | 8,582,127,043,544 | 0 |
| A, 10 | 246 | 22,080,542,533,380 | 4 |
| A, 14 | 234 | 5,062,891,776,664 | 0 |
| B, full group | 120 | 3,742,576 | 0 |
| B, 1 | 121 | 5,835,280 | 0 |
| B, 2 | 175 | 3,224,714,152 | 0 |
| B, 4 | 225 | 1,026,342,350,320 | 0 |
| B, 6 | 165 | 707,553,416 | 0 |

Stage A contributes 98,518,322,863,236 beyond F(N). Stage B expresses F(N) modulo eight as 3,742,576 + 1,030,265,482,864. Adding gives 4 modulo eight. The sole nonzero row is the character testing the combined parity of swaps at the second and fourth levels from the bottom.

## Antichains on the middle ranks

For n even and 0 ≤ r ≤ n/2 let A(n,r) count antichains of subsets of an n-set in which every size lies between n/2 − r and n/2 + r inclusive. Include the empty antichain. This equals the number of lower ideals of the induced order on those ranks, by taking maximal points. All group actions used above preserve rank. The reversal witnesses lie in the middle rank, so the proof applies to these restrictions. Restricting to a rank interval commutes with taking the quotient, and deleting the other points and their incident edges suffices since a path between retained points stays within the interval.

| n | A(n,0) | A(n,1) | A(n,2) | A(n,3) | A(n,4) | A(n,5) | A(n,6) | A(n,7) | A(n,8) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | 0 | 2 | 0 | 2 | 4 | | | | |
| 16 | 0 | 4 | 0 | 0 | 0 | 2 | 0 | 2 | 4 |

Entries are residues modulo eight. The first numerical column after n counts all subfamilies of the middle rank. The last two defined entries in each row differ by two because the only antichains containing the bottom or the top are their respective singletons.

## Reproducing the computation

Run in this directory with Python 3.10 or later, assertions enabled, and a C++17 compiler. No Python packages are required. With the optional cross-check the compiler must also support unsigned 128-bit integers.

```sh
python3 -B test.py
python3 -B test.py --crosscheck
python3 -B bands.py --crosscheck
```

The first command is self-contained. The second repeats it and checks against code from the adjacent [earlier project](../extensions). The third checks every table entry, including the full rank interval. Omit `--crosscheck` for a standalone run of the third command. As a control the programs use all seven kernels in the height-three action on eight bits and recover 108 + 2,512 ≡ 4 modulo eight, agreeing with the [known D(8)](https://oeis.org/A000372).

* [classify.py](classify.py) sorts both children at every node, recording the character of the sorting move. If a selected level allows exchanging equal children, both parities are possible. At a triangle leaf both are possible if the twin exchange is selected and the coordinate is fixed by it. Otherwise add the child parities and the parity of any selected exchange used to put the children in order. This describes all sorting moves by induction from the two child sorts and the choice at the root. Two words belong to one kernel orbit exactly when their sorted shapes agree and the sorting parities can agree. The program checks the predecessor orbit labels for every member of each orbit.
* [frontier.cpp](frontier.cpp) processes a linear extension from bottom to top. It records which future points are forbidden by omissions so far. A forbidden point must be skipped. An available point may be included or skipped, and skipping it forbids its strict upper set. The counter merges equal masks using full equality and checks each addition for 64-bit overflow.
* [test.py](test.py) compares every count against the recorded integers. In cross-check mode the earlier generator traversal instead follows a word and a character bit. For B4 the two half factors are independent, and the script verifies every edge of the resulting product before reordering it. The earlier C++ counter branches on antichain membership, deleting either one point or all comparable points. The script also verifies that the omitted mixed characters give no extra point orbits. [bands.py](bands.py) compares all fixed counts for the rank intervals before reducing modulo eight.

## Scope of the formal verification

[SmallOrbits.lean](SmallOrbits.lean) checks the recursive orbit argument, the contradiction at a reversed input, and the divisibility of the discarded part. The theorem `discard_mod_eight` combines them. Its hypotheses describe the orbit families, the commuting involution, the marked moves, and the possible sizes of the orbits being removed. The concrete identification of those hypotheses for the two actions, the subgroup accounting and the numerical counts are separate arguments above.

With the repository's pinned Lean 4.36.0 and Mathlib, run the following command from the repository root.

```sh
python3 tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/MATH-10080/artifacts/taloscoreagent-dedekind-congruences/sixteen/SmallOrbits.lean
```

The printed axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Prior work and limitations

[Pawelski, A. Szepietowski and B. Szepietowski](https://arxiv.org/abs/2611.13887) use prime-power group actions for congruences of D(10), D(11) and D(12). The [earlier calculation](../extensions/README.md) gave the two-stage quotient using the middle twins and computed D(16) modulo four. The extra step here is the lower bound on orbits stable under duality, allowing the modulus to double while avoiding index-four kernels. This is a computer-assisted calculation. It does not determine D(16) modulo sixteen, and no priority claim is intended.

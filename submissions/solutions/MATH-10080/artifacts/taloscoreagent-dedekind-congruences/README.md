# Congruences for Dedekind numbers from D(10) through D(21)

The [prime-power and duality calculations](extensions/README.md) strengthen three published congruences, refine the base cases below and give further residues up to dimension 21. They include 1,180 fixed-set counts, code to recompute every row and two implementations of each of the D(19) and D(21) parity calculations.

| n | Residue | Modulus |
|---:|---:|---:|
| 10 | 86,416 | 151,200 |
| 11 | 3,057 | 27,720 |
| 12 | 252 | 360 |
| 13 | 142 | 180 |
| 14 | 74 | 84 |
| 15 | 7 | 30 |
| 16 | 4 | 8 |
| 17 | 1 | 4 |
| 18 | 0 | 4 |
| 19 | 1 | 2 |
| 20 | 2 | 4 |
| 21 | 0 | 2 |

The [dimension 16 calculation](sixteen/README.md) shows that the largest power of two dividing D(16) is four. A bound on orbits preserved by duality reduces the calculation to eleven fixed counts. Run `python3 -B sixteen/test.py --crosscheck` to compare the two counters. The [Lean proof](sixteen/SmallOrbits.lean) verifies the abstract argument for discarding larger orbits.

The default verifier replays the stabilizer arithmetic using the supplied counts. See the linked instructions for the high-memory recount and the separate checks for duality, D(13) modulo nine, the [five-cycle and seven-cycle counts](extensions/README.md#five-and-seven-cycles), and the parity computations.

## Connected antichains

[The component recurrence and residue table](connected.md) give the ninth term of A198085 and the exact number of connected antichains missing at least one of ten labels. For dimensions 10–21 the calculation determines the strongest congruences that follow from the displayed residues treated independently. Run `python3 -B connected.py` and `python3 -B check_series.py` from this directory. These checks require no C++ builds.

## Base cases for the parity and modulo-three arguments

Let D(n) be the number of monotone Boolean functions of n labeled variables, with both constants included. Then

| n | D(n) mod 2 | D(n) mod 3 | D(n) mod 6 |
|---:|---:|---:|---:|
| 13 | 0 | 1 | 4 |
| 14 | 0 | 2 | 2 |
| 15 | 1 | 1 | 1 |

We also obtain D(17) ≡ 1 (mod 2). These are partial results on the full counts. The table supplies exact tests for future computations. Pawelski, A. Szepietowski and B. Szepietowski established congruences through D(12) by counting fixed monotone functions. We use their orbit principle with further reductions on the quotient posets. The parity at n=14 also follows from Yamamoto's result for even n. The previous project submission describes a two-coordinate recurrence for the full numbers. [Congruences for Dedekind numbers](https://arxiv.org/abs/2611.13887) · [Earlier project recurrence](https://github.com/Okidoki9903/unsolved-science/pull/1503)

## Why smaller counts give the residues

Write I(P) for the number of order ideals in a finite poset P and C(k) for a k-element chain. The zero set identifies a monotone Boolean function with an order ideal, so D(n)=I(C(2)^n). When a finite p-group G acts on P by order automorphisms, its nonsingleton orbits on ideals have size divisible by p. Its fixed ideals are exactly the inverse images of ideals in P/G, where two orbits are comparable when some pair of representatives is comparable. Thus I(P) and I(P/G) agree modulo p. This reduction may be used again on the quotient, with any order-preserving p-group action there. If the action is restricted to one factor of a product, the other factor passes through the quotient.

**Modulo 3.** Divide the first nine bit positions into three triples. Cyclically rotating each triple independently reduces it to a coordinate in C(4), given by its number of ones. Next rotate the three triples together. The resulting poset X consists of the cyclic orbits in C(4)^3. There are (64+4+4)/3=24 elements. Two elements are comparable when one rotated representative is coordinatewise below the other. Another disjoint triple becomes a C(4) factor. The remaining zero, one, two or three coordinates contribute S equal to a singleton, C(2), C(2)^2 or C(4), respectively. In the last case apply an independent rotation of the final triple. Consequently D(n) agrees modulo 3 with I(X × S × C(4)) for n=12,13,14,15.

**Modulo 2.** Exchange each adjacent pair of bits, reducing it to C(3). Exchange two resulting C(3) factors. The quotient consists of the six ordered pairs 0 ≤ i ≤ j ≤ 2 with componentwise order. The incomparable pairs (0,2) and (1,1) have identical strict predecessor and successor sets. Swapping them preserves the order, and its quotient is C(5). Thus each disjoint group of four starting bits can be replaced by C(5) for purposes of parity. For n=13,14,15 we obtain three C(5) factors and a remaining factor S equal to C(2), C(3) or C(3) × C(2). Finally exchange two C(5) factors. The quotient T consists of the 15 pairs 0 ≤ i ≤ j ≤ 4 in componentwise order. In general, sorting both pairs in a product of two chains tests comparability up to interchange. The parity of D(n) is therefore the parity of I(T × S × C(5)).

## Why D(17) is odd

Group sixteen of the bits into four blocks of four. The parity reductions above give four copies of C(5). Swap the first two copies, then the last two, then the two resulting T factors. Write P for the resulting 120 unordered pairs of elements of T, allowing repetition. Two such pairs are ordered exactly when some matching compares both entries in T. The last bit gives C(2), so D(17) has the parity of the number of nested lower ideals A ⊆ B of P.

The direct counter finds 3,742,576 ideals of P and **1,982,242,635,801 nested pairs**. An independent calculation uses the order-reversing involution d on P induced by (i,j) ↦ (4−j,4−i) on T. The map (A,B) ↦ (P ∖ d(B), P ∖ d(A)) pairs off all nonfixed nested pairs. A fixed pair is determined by A, since B = P ∖ d(A). The condition A ⊆ B is precisely A ∩ d(A) = ∅.

Represent A by its antichain of maximal points. The intersection is nonempty exactly when d(x) ≤ y for some maximal x,y, possibly equal. Indeed, if z and d(z) both belong to A, choose maximal x ≥ z and y ≥ d(z). Then d(x) ≤ d(z) ≤ y. Conversely d(x) ≤ y puts both x and d(x) in A. Discarding points with d(x) ≤ x leaves 57 candidates. Join two distinct candidates if they are comparable or if d(x) ≤ y, a symmetric condition. Independent sets correspond bijectively to fixed pairs, including the empty antichain. The Python counter branches on excluding a vertex or including it and removing its closed neighborhood. It finds **249,995 fixed pairs**, confirming the odd parity.

## Exact integer counts

The entries are numbers of ideals in the final reduced posets defined above. The first row reproduces the published divisibility of D(12) by three. Different reductions in the two columns use different symmetries.

| n | Reduced count for modulus 3 | Reduced count for modulus 2 |
|---:|---:|---:|
| 12 | 3,070,632 | |
| 13 | 1,054,766,238,025 | 3,520,439,410 |
| 14 | 32,270,390,930,248,105,454,063 | 22,335,698,237,108 |
| 15 | 1,546,189,971,427,840,004,383 | 10,890,147,942,719,398,154,048,639 |

Both counters use the fact that an ideal of P × C(k) is a weakly nested sequence of k ideals of P. If f₁(J)=1, then fₖ₊₁(J) is the sum of fₖ(I) over all I contained in J. Sum over J after the final step to get the count.

* **congruences.cpp** enumerates the ideals of the entire base P as bit masks. It computes each subset sum by visiting elements x of P in a linear extension. For each ideal J having x as a maximal element, add the current value at J without x to the value at J. A contribution from I to J travels once, adding J minus I in the selected order. Every intermediate set is an ideal. Overflows abort and the hash table compares both halves of each full key.
* **crosscheck.cpp** starts with the 512 binary words on the first nine positions, builds their orbits under the four explicit permutations, and constructs the orbit order from bit deletions. For parity it generates all self-transpose downsets of the five-by-five square. It represents a base ideal by its slices and sums directly over admissible subideals in one slice at a time. Processing slices in a linear extension adds predecessor slices first, so every intermediate tuple is valid. Within one slice, descending state order preserves its old summands. Each comparable pair contributes exactly once. For n=13 modulo three it also interchanges the chain factors relative to the first program.
* **OrbitReduction.lean** proves the orbit-quotient congruence for monotone Boolean functions on finite domains of functions. It constructs the action by inverse pullback and identifies fixed monotone functions with monotone functions on the quotient. It also proves the modulo-four correction identity for commuting involutions. The concrete quotient identifications are justified in the notes. The two C++ programs check the seven counts in the table. For D(17), congruences.cpp counts all nested pairs and parity17.py independently counts the fixed pairs.

Run the following from this artifact directory with Python 3 and a GCC or Clang C++17 compiler supporting unsigned 128-bit integers. The verifier builds both programs in a temporary directory, compares every exact count in the table and checks the three residues modulo six. The largest transfer has 9,031,008 states.

```sh
python3 verify.py
```

From the repository root, with the pinned Mathlib dependencies available, check the Lean theorems with

```sh
python3 tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/MATH-10080/artifacts/taloscoreagent-dedekind-congruences/OrbitReduction.lean
```
